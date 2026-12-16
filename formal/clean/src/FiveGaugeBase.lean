import Assembly9

/-! Constant tangential relabelling in homogeneous degree five.
A scalar χ adds (χ,0,0) to the position. The corresponding normal
increment has metric pairing χ with the first coordinate vector
and zero with the second, by the conic relation. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.Step.FiveGauge
open QSR.Projection.Gauged

def tangent (r : ℝ) : Triple := (r,0,0)
def normal (p : AtPoint) (r : ℝ) : Triple := (0,p.x^2*r,p.y/p.c*r)

def shift (A : ℝ → Triple) (χ : ℕ → ℝ) (F : Jets) : Jets := fun n j =>
  if n = 5 then F n j + A (χ j) else F n j

def turn (c : ℝ) (χ : ℕ → ℝ) (j : ℕ) :=
  (-1/c)*((j:ℝ)+1)*χ (j+1) -
    if j = 0 then 0 else -c*(6-(j:ℝ))*χ (j-1)

def changeData (w : Data) (c : ℝ) (χ : ℕ → ℝ) : Data where
  mass := w.mass
  mass_one := w.mass_one
  mass_out := w.mass_out
  flux n j := if n = 5 then w.flux n j - turn c χ j else w.flux n j
  flux_one := w.flux_one
  flux_out := w.flux_out
  rad n j := if n = 5 then w.rad n j + 5*χ j else w.rad n j
  pair := w.pair
  vol := w.vol
  rot := w.rot

def Linear (w : Data) : Prop :=
  w.flux 1 0 - w.mass 1 0 = 2 ∧ w.flux 1 1 - w.mass 1 1 = 0

def correction (w : Data) (desired : ℕ → ℝ) (j : ℕ) :=
  if j ≤ 5 then (desired j-w.rad 5 j)/5 else 0

theorem target (w : Data) (c : ℝ) (desired : ℕ → ℝ) (j : ℕ) (hj : j ≤ 5) :
    (changeData w c (correction w desired)).rad 5 j = desired j := by
  simp only [changeData,correction,if_pos hj,if_true]
  ring

theorem chart_linear (w : Params ℝ ℝ) (l : Fin 5 → ℝ) : Linear (chart w l) := by
  norm_num [Linear,chart,fluxI,current,mass,density,form,term,ψ]

theorem duality (p : AtPoint) (r : ℝ) :
    p.metric (normal p r) eU = r ∧ p.metric (normal p r) eV = 0 := by
  have hc := p.hc.ne'
  simp [AtPoint.metric,normal,eU,eV]
  constructor
  · field_simp
    linear_combination -r*p.c^2*p.conic
  · ring

theorem connection (p : AtPoint) (u v : Triple) (r : ℝ) :
    p.conn (u+tangent r) v = p.conn u v + normal p r := by
  simp [AtPoint.conn,tangent,normal]
  constructor <;> ring

theorem shift_lo (A : ℝ → Triple) (χ : ℕ → ℝ) (F : Jets) {n : ℕ} (hn : n < 5) (j : ℕ) :
    shift A χ F n j = F n j := if_neg hn.ne

theorem shift_hi (A : ℝ → Triple) (χ : ℕ → ℝ) (F : Jets) (j : ℕ) :
    shift A χ F 5 j = F 5 j + A (χ j) := if_pos rfl

theorem shift_out (A : ℝ → Triple) (ha : A 0 = 0) (χ : ℕ → ℝ) (hc : ∀ j, 5 < j → χ j = 0)
    (F : Jets) (out : ∀ n, n ≤ 5 → ∀ j, n < j → F n j = 0)
    (n : ℕ) (hn : n ≤ 5) (j : ℕ) (hj : n < j) : shift A χ F n j = 0 := by
  by_cases n5 : n = 5
  · subst n
    rw [shift_hi,out 5 hn j hj,hc j hj,ha,add_zero]
  · rw [shift_lo _ _ _ (by omega),out n hn j hj]

variable {p : ℝ → AtPoint} {w : Data} {F V B : ℝ → Jets}

theorem magnetic_linear (a : Trial 3 p w F V B) (h : Linear w) (s : ℝ) :
    (B s 1 0).1 = 1 ∧ (B s 1 1).1 = 0 := by
  have h0 := (a.test s).field 0 (by decide) 0 le_rfl
  rw [num_axis a s] at h0
  have b0 : B s 0 0 = eT := by simpa [conv,w.mass_one,scale] using h0
  have vx := a.vel s 1 le_rfl (by decide) 0
  have vy := a.vel s 1 le_rfl (by decide) 1
  rw [show (fun t => F t 1 0) = fun _ => eU from funext (fun t => (a.test t).left),
    (a.test s).left,deriv_const'] at vx
  rw [show (fun t => F t 1 1) = fun _ => eV from funext (fun t => (a.test t).right),
    (a.test s).right,deriv_const'] at vy
  have f0 := congrArg Prod.fst ((a.test s).field 1 (by decide) 0 (by decide))
  have f1 := congrArg Prod.fst ((a.test s).field 1 (by decide) 1 (by decide))
  norm_num [conv,Finset.sum_range_succ,num,w.mass_one,w.flux_one,
    w.mass_out 1 (by decide),w.flux_out 1 (by decide),AtPoint.spin,scale,b0,
    (a.test s).base,(a.test s).left,(a.test s).right,(a.test s).outF 1 (by decide) 2 (by decide),
    (a.test s).outV 0 (by decide) 1 (by decide),(a.test s).outB 0 (by decide) 1 (by decide),
    vx,vy,AtPoint.conn,eT,eU,eV] at f0 f1
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

end QSR.Integration.Ord.Lead.Perm.Body.Step.FiveGauge
