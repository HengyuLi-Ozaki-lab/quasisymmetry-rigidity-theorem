import AtomsW0q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
namespace RewriteW0q

private theorem zero_read (x : Term55) (hx : isNil x = true) :
    readW0q h r x = 0 := by
  cases x <;> try exact False.elim (Bool.false_ne_true hx)
  next n =>
    change (n == 0) = true at hx
    have e : n = 0 := beq_iff_eq.mp hx
    subst n
    exact readNil h r

private theorem eval_plus (x y : Term55) :
    readW0q h r (plus x y) = readW0q h r x+readW0q h r y := by
  unfold plus
  split
  · next hx => rw [zero_read h r x hx,zero_add]
  split
  · next hy => rw [zero_read h r y hy,add_zero]
  rfl

private theorem eval_times (x y : Term55) :
    readW0q h r (times x y) = readW0q h r x * readW0q h r y := by
  unfold times
  split
  · next ok =>
      rw [readNil]
      rcases Bool.or_eq_true_iff.mp ok with hx|hy
      · rw [zero_read h r x hx,zero_mul]
      · rw [zero_read h r y hy,mul_zero]
  rfl

private theorem eval_minus (x y : Term55) :
    readW0q h r (minus x y) = readW0q h r x - readW0q h r y := by
  unfold minus
  split
  · next hy => rw [zero_read h r y hy,sub_zero]
  rfl

private theorem eval_over (x y : Term55) :
    readW0q h r (over x y) = readW0q h r x / readW0q h r y := by
  unfold over
  split
  · next hx => rw [readNil,zero_read h r x hx,zero_div]
  rfl

private theorem eval_negative (x : Term55) :
    readW0q h r (negative x) = -(readW0q h r x) := by
  unfold negative
  split
  · next hx => rw [readNil,zero_read h r x hx,neg_zero]
  rfl

private theorem quotient (x y : K) :
    (δ x-x/y*δ y)/y = δ (x/y) := by
  simp only [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul]
  ring

theorem rate_spec (t : Term55) :
    readW0q h r (rate t) = δ (readW0q h r t) := by
  induction t with
  | atom n => exact dAtom_spec h r n
  | lit n =>
    change readW0q h r nil = δ (n:K)
    rw [readNil]
    simpa only [map_natCast] using (δ.map_algebraMap (n:ℂ)).symm
  | add x y ix iy =>
    change readW0q h r (plus (rate x) (rate y)) = δ (readW0q h r x+readW0q h r y)
    rw [eval_plus,ix,iy,map_add]
  | mul x y ix iy =>
    change readW0q h r (plus (times (rate x) y) (times x (rate y))) =
      δ (readW0q h r x * readW0q h r y)
    rw [eval_plus,eval_times,eval_times,ix,iy,Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  | sub x y ix iy =>
    change readW0q h r (minus (rate x) (rate y)) = δ (readW0q h r x-readW0q h r y)
    rw [eval_minus,ix,iy,map_sub]
  | div x y ix iy =>
    change readW0q h r (over (minus (rate x) (times (.div x y) (rate y))) y) =
      δ (readW0q h r x / readW0q h r y)
    rw [eval_over,eval_minus,eval_times,ix,iy]
    exact quotient _ _
  | neg x ix =>
    change readW0q h r (negative (rate x)) = δ (-(readW0q h r x))
    rw [eval_negative,ix,map_neg]
  | inv x _ => rfl
  | der x _ => rfl
  | pow x n ix =>
    change readW0q h r (if n=0 then nil else times (.mul (.lit n) (.pow x (n-1))) (rate x)) =
      δ (readW0q h r x ^ n)
    split
    · subst n
      rw [readNil,pow_zero]
      simpa only [map_one] using (δ.map_algebraMap (1:ℂ)).symm
    rw [eval_times,ix,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,←mul_assoc]
    rfl

theorem clean_spec (t : Term55) :
    readW0q h r (clean t) = FourN.readW0n h r t := by
  induction t with
  | atom n => exact copyAtom_spec h r n
  | lit _ => rfl
  | add x y ix iy => exact congrArg₂ (fun a b : K => a+b) ix iy
  | mul x y ix iy => exact congrArg₂ (fun a b : K => a*b) ix iy
  | sub x y ix iy => exact congrArg₂ (fun a b : K => a-b) ix iy
  | div x y ix iy => exact congrArg₂ (fun a b : K => a/b) ix iy
  | neg x ix => exact congrArg (fun a : K => -a) ix
  | inv x ix => exact congrArg (fun a : K => a⁻¹) ix
  | pow x n ix => exact congrArg (fun a : K => a^n) ix
  | der x ix => exact (rate_spec h r (clean x)).trans (congrArg δ ix)


end RewriteW0q
end QSR.Integration.Ord.AxisField.Lower
