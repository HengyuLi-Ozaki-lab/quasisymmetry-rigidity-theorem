import AdjustW4l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 14000000
set_option maxRecDepth 74000
set_option Elab.async false
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

open Drift4d
variable {σ : ℕ → K}
noncomputable def byD : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => false) (fun j => decide (j=10))
    (fun _ _ _ _ => false) (fun _ _ _ _ => false)

noncomputable def strip : Form65 → Form65 :=
  @Form65.rec (fun _ => Form65) (fun _ => .lit 0) (fun _ => .lit 0)
    (fun _ _ _ _ => .lit 0) (fun x y _ r => if byD x then y else .mul x r)

noncomputable def dividesD : Form65 → Bool :=
  @Form65.rec (fun _ => Bool) (fun _ => false) (fun _ => false)
    (fun _ _ _ _ => false) (fun x _ _ r => byD x || r)

theorem byDSpec (x : Form65) (q : byD x=true) : x.eval σ=σ 10 := by
  cases x with
  | atom j =>
    change decide (j=10)=true at q
    rw [of_decide_eq_true q];rfl
  | lit | add | mul => contradiction

theorem pull (f : Form65) (ok : dividesD f=true) :
    f.eval σ = σ 10*(strip f).eval σ := by
  induction f with
  | lit n => contradiction
  | atom j => contradiction
  | add x y _ _ => contradiction
  | mul x y _ ih =>
    change (byD x || dividesD y)=true at ok
    change x.eval σ*y.eval σ=σ 10*(if byD x then y else Form65.mul x (strip y)).eval σ
    split
    · rename_i h
      rw [byDSpec x h]
    · rename_i h
      have z := (Bool.or_eq_true _ _).mp ok
      change x.eval σ*y.eval σ=σ 10*(x.eval σ*(strip y).eval σ)
      rw [ih (z.resolve_left h)]
      ring

theorem stripUsable (f : Form65) (ok : dividesD f=true) (h : usableForm f=true) :
    usableForm (strip f)=true := by
  induction f with
  | lit n => contradiction
  | atom j => contradiction
  | add x y _ _ => contradiction
  | mul x y _ ih =>
    change (byD x || dividesD y)=true at ok
    change (usableForm x && usableForm y)=true at h
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    change usableForm (if byD x then y else Form65.mul x (strip y))=true
    split
    · exact v
    · rename_i hz
      exact Bool.and_eq_true_iff.mpr ⟨u,ih ((Bool.or_eq_true _ _).mp ok |>.resolve_left hz) v⟩

theorem lifted (h : Inside σ (chartRing σ)) (sq : σ 0^2 = -1)
    (na : σ 9 ≠ 0) (nd : σ 10≠0) (ng : σ 1≠0)
    {f a b v e : Form65} (ok : exact133 (sub f (parts a b v e)) = true)
    (factor : dividesD a=true)
    (ma : usableForm a=true) (mb : usableForm b=true)
    (mv : usableForm v=true) (me : usableForm e=true) :
    f.eval σ/(σ 9*σ 10) ∈ scaledRing σ := by
  have eq := exact_spec133 sq _ ok
  rw [read_sub] at eq
  rw [sub_eq_zero.mp eq]
  let S := scaledRing σ
  have hS : ∀ j, usable j → σ j ∈ S := fun j hj => incR nd (h.slots _ hj)
  change (σ 9*a.eval σ+(coreX140.eval σ*b.eval σ+
    (coreV140.eval σ*v.eval σ+coreB140.eval σ*e.eval σ)))/(σ 9*σ 10) ∈ S
  have ha : a.eval σ=σ 10*(strip a).eval σ := pull a factor
  obtain ⟨x,t,u⟩ := adjusted ng
  rw [ha,←mul_assoc,add_div,add_div,add_div,mul_div_cancel_left₀ _ (mul_ne_zero na nd),
    mul_div_right_comm,mul_div_right_comm (coreV140.eval σ),mul_div_right_comm (coreB140.eval σ)]
  exact S.add_mem (readForm hS _ (stripUsable a factor ma)) (S.add_mem (S.mul_mem x (readForm hS _ mb))
    (S.add_mem (S.mul_mem t (readForm hS _ mv)) (S.mul_mem u (readForm hS _ me))))

theorem liftedSpeeds (h : Inside σ (chartRing σ)) (sq : σ 0^2 = -1)
    (na : σ 9 ≠ 0) (nd : σ 10≠0) (ng : σ 1≠0) :
    let j := σ 9*σ 10
    let S := scaledRing σ
    corrX.eval σ/j∈S ∧ corrZ.eval σ/j∈S ∧ corrP.eval σ/j∈S := by
  refine ⟨lifted h sq na nd ng matchX ?_ ?_ ?_ ?_ ?_,
    lifted h sq na nd ng matchZ ?_ ?_ ?_ ?_ ?_,lifted h sq na nd ng matchP ?_ ?_ ?_ ?_ ?_⟩ <;>
    decide +kernel


end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

