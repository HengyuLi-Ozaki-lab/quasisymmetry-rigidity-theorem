import LeadCubic

/-! The weighted tangential combination at degree three loses its third
derivatives exactly after subtracting a multiple of R. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (c : Coeff) (y : Low)
def b1 :=
  (k y*t₁ c y-tau c y*v₀ c y+W₀ c y+2*c.b*u₂ c y-2*c.a*u₀ c y)/k y +
   k y*j y*(tau c y*u₁ c y+d y+2*c.b*v₁ c y-2*c.a*middle c y)+
   k y*(tau c y*u₀ c y+V₀ c y+c.b*v₀ c y)+
   2*(U₀ c y*u₁ c y+V₁ c y*v₀ c y)+2*(W₁ c y*u₀ c y+Z₁ c y*middle c y)-c.K/2

def b2 :=
  (k y*t₂ c y-tau c y*v₁ c y-c.a*u₁ c y)/k y +
   k y*j y*(tau c y*u₂ c y-c.a*v₀ c y)+
   k y*(tau c y*u₁ c y+d y+2*c.b*v₁ c y-2*c.a*middle c y)+
   2*(U₀ c y*u₂ c y+V₁ c y*v₁ c y)+2*(W₁ c y*u₁ c y+Z₁ c y*v₀ c y)

def b3 :=
  k y*(tau c y*u₂ c y-c.a*v₀ c y)+2*(W₁ c y*u₂ c y+Z₁ c y*v₁ c y)

def cov (k j t1 t2 t3 : ℝ) :=
  -k^2*t1+2*k^2*j*t2-(3/k^2+3*k^2*j^2)*t3

def C :=
  -(xr c y+x₀ c y)-2*(2*c.a*k y*j y-d y)*middle c y-
   d y/k y^2*u₁ c y+(d y*j y+k y*e y)*v₀ c y

def E :=
  dw c y - d y*v₀ c y - 2*d y/k y^2*u₂ c y +
     2*(d y*j y+k y*e y)*v₁ c y

def L :=
  -(k y*d y*(u₁ c y-j y*2*u₂ c y)) + k y^2*e y*u₂ c y

def baseG :=
  cov (k y) (j y) (-b1 c y/3) (-b2 c y/3) (-b3 c y/3) +
    k y^2/6*(C c y-j y*E c y) + L c y/k y

theorem contract (k j u1 u2 v0 v1 b0 t1 t2 t3 : ℝ) (hk : k ≠ 0) :
    cov k j (-(t1 + (u1/k+k*j*v0+k*b0))/3) (-(t2 + (u2/k+k*j*v1+k*v0))/3)
      (-(t3+k*v1)/3) =
    cov k j (-t1/3) (-t2/3) (-t3/3) +
      k^2/6*((2*k*b0-u1/k-k*j*v0)-j*(k*v0-2/k*u2-2*k*j*v1)) +
      (v1+k^2*(u1-j*2*u2)/2)/k := by
  unfold cov
  field_simp
  ring

variable (r : Remaining) (h : Ready u m) (s : m.interval)
include h

theorem bases :
    let c := par m r
    let y := low m s.val
    let x := m.params r
    let p := qpos m r
    n1 x p s = b1 c y ∧ n2 x p s = b2 c y ∧ n3 x p s = b3 c y := by
  obtain ⟨U,V,W,Z⟩ := frame_eq r h s
  have tu : (qpos m r).u = (pos2 m r).u := by rw [qeq]
  have tv : (qpos m r).v = (pos2 m r).v := by rw [qeq]
  have tt : (qpos m r).t = (pos2 m r).t := by rw [qeq]
  simp only [n1,n2,n3,tu,tv,tt,position_u r h s,position_t r h s,position_v r h s,qh r h s,
    U,V,W,Z,torsion r h s]
  exact ⟨rfl,rfl,rfl⟩

def tangent3 (m : Mark Ω B Ψ) (r : Remaining) (s : m.interval) (i : Fin 4) :=
  cubic (m.params r) (qpos m r) s i

def G (m : Mark Ω B Ψ) (r : Remaining) (s : m.interval) :=
  cov (Pivot.k m s.val) (S m s.val) (tangent3 m r s 1) (tangent3 m r s 2) (tangent3 m r s 3)

theorem contraction :
    G m r s - (Pivot.k m s.val)^2 * R m r s.val / 6 = baseG (par m r) (low m s.val) := by
  let y := low m s.val
  let c := par m r
  have hk := (m.k_pos r s).ne'
  have hz : (m.params r).D (fun _ => 0) s = 0 := by
    simpa using m.D_restrict (fun _ => (0:ℝ)) s
  obtain ⟨a,b,w⟩ := bases r h s
  obtain ⟨u1,u2,v0,v1⟩ := rates r h s
  have tu : (qpos m r).u = (pos2 m r).u := by rw [qeq]
  have tv : (qpos m r).v = (pos2 m r).v := by rw [qeq]
  have f : G m r s =
      cov (k y) (j y) (-b1 c y/3) (-b2 c y/3) (-b3 c y/3) +
      k y^2/6*((2*k y*vel m (middle c) s.val-vel m (u₁ c) s.val/k y-
        k y*j y*vel m (v₀ c) s.val)-j y*E c y) + L c y/k y := by
    unfold G tangent3
    rw [projection1 _ _ s hk hz,projection2 _ _ s hk hz,projection3 _ _ s hk hz,a,b,w]
    unfold dn1 dn2 dn3
    rw [qhD r h s,tu,tv,show (m.params r).D = m.D from rfl,u1,u2,v0,v1]
    rw [show Pivot.k m s.val = (m.params r).k s from rfl,show S m s.val = (m.params r).S s from rfl]
    rw [contract _ _ _ _ _ _ _ _ _ _ hk]
    have e1 : k y*vel m (v₀ c) s.val - 2/k y*vel m (u₂ c) s.val -
        2*k y*j y*vel m (v₁ c) s.val = E c y := comboW h s.val c
    have e2 : vel m (v₁ c) s.val+k y^2*(vel m (u₁ c) s.val-j y*2*vel m (u₂ c) s.val)/2 =
        L c y := by
      rw [qvRate h s c]
      unfold L
      dsimp only [y]
      ring
    rw [← e1,← e2]
    rfl
  have t : 2*k y*vel m (middle c) s.val-vel m (u₁ c) s.val/k y-
        k y*j y*vel m (v₀ c) s.val = R m r s.val + C c y := by
    have rate := qhRate r h s
    dsimp only at rate
    rw [comboX h s.val] at rate
    unfold C
    dsimp only [c,y] at rate ⊢
    simp only [neg_div] at rate
    linarith only [rate]
  rw [f,t]
  unfold baseG
  change _ - k y^2 * R m r s.val / 6 = _
  dsimp only [c,y]
  ring

end QSR.Integration.Ord.Lead
