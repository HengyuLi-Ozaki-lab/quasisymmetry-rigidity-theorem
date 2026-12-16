import BodyParams

/-! Permanent-branch quadratic position in the original frame.
The only entry equations needed are the two pressure relations. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open private pe_u0 pe_u1 pe_u2 pe_t2 from PinEval

variable (c : Coeff) (k d : ℝ)

def rawQuad0 : Triple :=
  (0,(c.p 0-1-c.b*c.l/2+c.l^2/(4*k^2)+d^2*c.l^2/(4*c.a^2))/(2*k),
    d*(c.b*c.l/2-c.p 0)/(2*c.a))
def rawQuad1 : Triple :=
  (0,d*c.l^2/(4*c.a),-k*(c.p 0-1-c.b*c.l/2+c.l^2/(4*k^2)))
def rawQuad2 : Triple :=
  (0,(c.p 2-c.a*c.l/2+k^2*c.l^2/4)/(2*k),-d*c.l/4+d*c.p 2/(2*c.a))

set_option maxHeartbeats 1200000

theorem raw_values (ha : c.a ≠ 0) (hk : k ≠ 0)
    (p1 : c.p 1 = 0) (p2 : c.b*c.p 2 = c.a*(c.p 0-2)) :
    let y := data c k d
    (t₀ c y,u₀ c y,middle c y) = rawQuad0 c k d ∧
    (t₁ c y,u₁ c y,v₀ c y) = rawQuad1 c k d ∧
    (t₂ c y,u₂ c y,v₁ c y) = rawQuad2 c k d := by
  have T0 : t₀ c (data c k d) = 0 := by
    simp only [t₀,Lead.k,Lead.d,j,e,data,en]
    field_simp
    ring
  have T1 : t₁ c (data c k d) = 0 := by
    simp only [t₁,Lead.k,Lead.d,j,e,data,en]
    field_simp
    ring
  have U1 := pe_u1 c k d ha hk
  rw [p1,zero_div,zero_add] at U1
  have V0 : v₀ c (data c k d) = -k*(c.p 0-1-c.b*c.l/2+c.l^2/(4*k^2)) := by
    rw [v₀,pe_u0 c k d ha hk,U1]
    simp only [Lead.k,j,data]
    field_simp
    ring
  have V1 : v₁ c (data c k d) = -d*c.l/4+d*c.p 2/(2*c.a) := by
    rw [v₁,U1,pe_u2 c k d ha hk]
    simp only [Lead.k,j,data]
    field_simp
    ring
  have Vh : middle c (data c k d) = d*(c.b*c.l/2-c.p 0)/(2*c.a) := by
    rw [Var.middle_total c (data c k d) ha hk,total_eq c k d ha hk,pre,U1,V0,tr,p1,
      show 2*c.b*c.p 2 = 2*(c.a*(c.p 0-2)) by rw [mul_assoc,p2]]
    simp only [Lead.k,j,data]
    field_simp
    ring
  dsimp only
  rw [T0,T1,pe_t2 c k d ha hk,pe_u0 c k d ha hk,U1,pe_u2 c k d ha hk,Vh,V0,V1]
  exact ⟨rfl,rfl,rfl⟩

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem raw_quads (h : Ready u m) (pin : Pivot.PinneyCase m) (r : Remaining)
    (ent : Entry m r) (s : m.interval) :
    let c := par m r
    let k := Pivot.k m s
    let d := deriv (Pivot.k m) s
    posVec (qpos m r) s 0 = rawQuad0 c k d ∧
    posVec (qpos m r) s 1 = rawQuad1 c k d ∧
    posVec (qpos m r) s 2 = rawQuad2 c k d := by
  have ht (i : Fin 3) : (qpos m r).t i s = pos_t (par m r) (low m s) i := by
    rw [qeq]
    exact position_t r h s i
  have hu (i : Fin 3) : (qpos m r).u i s = pos_u (par m r) (low m s) i := by
    rw [qeq]
    exact position_u r h s i
  have hv (i : Fin 2) : (qpos m r).v i s = pos_v (par m r) (low m s) i := by
    rw [qeq]
    exact position_v r h s i
  dsimp only
  change ((qpos m r).t 0 s,(qpos m r).u 0 s,(qpos m r).h s) = _ ∧
    ((qpos m r).t 1 s,(qpos m r).u 1 s,(qpos m r).v 0 s) = _ ∧
    ((qpos m r).t 2 s,(qpos m r).u 2 s,(qpos m r).v 1 s) = _
  rw [ht,hu,qh r h,ht,hu,hv,ht,hu,hv,low_eq h pin r]
  exact raw_values (par m r) (Pivot.k m s) (deriv (Pivot.k m) s) m.a_ne
    (Pivot.positive h _).ne' ent.1 ent.2.1

end QSR.Integration.Ord.Lead.Perm.Body
