import Rat31

/-! Evaluate a formal weighted expression at the true measured jet.
The only derivative bound used to reach that jet is the first-row bound. -/
noncomputable section
namespace QSR.Integration.Ord.JetWeight
open QSR.Target QSR.LocalJet Lead AxisField
attribute [local instance] AxisField.axisModule AxisField.subModuleSelf AxisField.subModuleBase
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1500000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (v : Fiber δ (inc (curvature h)) (inc (shear h)))

theorem Rat.evaluate {g : Jet → ℝ} {n : ℕ} (a : Rat n g) (ds : v.W 1 (δ v.s)) :
    ∃ z : K, v.W n z ∧ (realBridge h).rel (fun t => g (jet m t.val)) z := by
  have j₁ : deriv (J m) = fun s => (deriv^[1] (Pivot.k m) s,deriv^[1] (S m) s) := pair_iter h 1
  have j₂ : deriv (deriv (J m)) = fun s =>
      (deriv^[2] (Pivot.k m) s,deriv^[2] (S m) s) := pair_iter h 2
  have j₃ : deriv (deriv (deriv (J m))) = fun s =>
      (deriv^[3] (Pivot.k m) s,deriv^[3] (S m) s) := pair_iter h 3
  let B := realBridge h
  have a₀ := pair_mem δ (inc (curvature h)) (inc (shear h)) (show 0 ≤ 1 by decide)
  have a₁ := pair_mem δ (inc (curvature h)) (inc (shear h)) (show 1 ≤ 1 by decide)
  have a₂ := v.first_weight _ a₁.1
  have b₂ := v.first_weight _ a₁.2
  have hv {i n : ℕ} (hx : v.W n (δ^[i] (inc (curvature h)))) :
      ∃ z : K, v.W n z ∧ B.rel (fun t => deriv^[i] (Pivot.k m) t.val) z :=
    ⟨_,hx,D^[i] (curvature h),(iterate_inc (curvature h) i).symm,
      fun s => congrFun (iter_lift i (f:=Pivot.k m) (fun t => (h.analytic t).2.1)) s⟩
  have hj {i n : ℕ} (hx : v.W n (δ^[i] (inc (shear h)))) :
      ∃ z : K, v.W n z ∧ B.rel (fun t => deriv^[i] (S m) t.val) z :=
    ⟨_,hx,D^[i] (shear h),(iterate_inc (shear h) i).symm,
      fun s => congrFun (iter_lift i (f:=S m) (fun t => (h.analytic t).2.2.2.2)) s⟩
  induction a with
  | const r => exact ⟨_,Fiber.W.base ((L h 1).algebraMap_mem (r:ℂ)),B.base r⟩
  | k => exact hv (i:=0) (Fiber.W.base a₀.1)
  | j => exact hj (i:=0) (Fiber.W.base a₀.2)
  | d => simp only [Lead.d,jet,low,j₁]; exact hv (i:=1) (Fiber.W.base a₁.1)
  | e => simp only [Lead.e,jet,low,j₁]; exact hj (i:=1) (Fiber.W.base a₁.2)
  | i => simp only [Lead.i,jet,low,j₂]; exact hv (i:=2) a₂
  | f => simp only [Lead.f,jet,low,j₂]; exact hj (i:=2) b₂
  | x => simp only [jet,j₃]; exact hv (i:=3) (Third.rate1 h v ds a₂)
  | y => simp only [jet,j₃]; exact hj (i:=3) (Third.rate1 h v ds b₂)
  | up _ le a =>
    obtain ⟨x,p,e⟩ := a
    exact ⟨x,p.up le,e⟩
  | add _ _ a b =>
    obtain ⟨_,p,e⟩ := a
    obtain ⟨_,q,t⟩ := b
    exact ⟨_,p.add q,B.add e t⟩
  | sub _ _ a b =>
    obtain ⟨_,p,e⟩ := a
    obtain ⟨_,q,t⟩ := b
    exact ⟨_,p.sub q,B.sub e t⟩
  | neg _ a =>
    obtain ⟨_,p,e⟩ := a
    exact ⟨_,p.neg,B.neg e⟩
  | mul _ _ a b =>
    obtain ⟨_,p,e⟩ := a
    obtain ⟨_,q,t⟩ := b
    exact ⟨_,p.mul q,B.mul e t⟩
  | div _ _ nz a b =>
    obtain ⟨_,p,e⟩ := a
    obtain ⟨_,q,t⟩ := b
    exact ⟨_,p.div q.base_mem,B.div e t (fun s => nz (jet m s.val) (Pivot.positive h s.val).ne')⟩
  | @congr n f g _ eq a =>
    have b : (fun t : m.interval => f (jet m t.val)) = fun t => g (jet m t.val) :=
      funext fun t => eq _ (Pivot.positive h t.val).ne'
    exact b ▸ a

theorem Rat.track {g : Jet → ℝ} {n : ℕ} (a : Rat n g) (ds : v.W 1 (δ v.s)) :
    ∃ z : AxisField.R, v.W n (inc z) ∧ ∀ s, z.val s = (g (jet m s) : ℂ) := by
  obtain ⟨_,p,z,rfl,e⟩ := a.evaluate h v ds
  exact ⟨z,p,e⟩

end QSR.Integration.Ord.JetWeight
