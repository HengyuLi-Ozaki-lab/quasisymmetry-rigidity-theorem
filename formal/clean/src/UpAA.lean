import ActualAA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LiftAA
open FaceZ



noncomputable def addHead (f : Term55) (n c : ℕ) : Term55 :=
  .sub f (.mul (.mul (.lit c) (.atom 2)) (.div (.pow (.atom 52) n) (.pow (.atom 0) 2)))

theorem headRead (r : Remaining) (f : Term55) (n c : ℕ) :
    readW0q h r (addHead f n c) =
      readW0q h r f-(c:K)*realInclusion m.a*(torque h^n/k h^2) := rfl

theorem testR : check 2 4 2 ((runCode (addHead upR 3 12)).plus baseR.neg) = true := by decide +kernel
theorem testH : check 2 6 3 ((runCode (addHead upH 4 20)).plus (shiftedH 2).neg) = true := by decide +kernel

abbrev Tiny (h : Ready u m) (z : K) := Divides (ringA h) ((uA h)^2) (vA h) z

theorem readHead (r : Remaining) (nt : torque h≠0) (n : ℕ) (f : Term55) {p : PackT.Data}
    (val : PackT.Correct (symbolW0q h r) 0 p)
    (ck : check 2 (2*n) n ((runCode f).plus p.neg) = true) :
    Tiny h (readW0q h r f / torque h^n) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  let s := k h/torque h
  let t := uA h
  have sk : s*t*k h=1 := by unfold s t uA;field_simp;ring
  have tz : s^2*t*torque h=1 := by unfold s t uA;field_simp;ring
  have g := actual r nt (s:=s) (memV h) (memU h) sk tz
  have c := (runCode_spec h r f).plus val.neg
  rw [neg_zero,add_zero] at c
  have z := g.transfer 2 c ck
  rw [pow_mul,←mul_pow,eq_inv_of_mul_eq_one_left tz,inv_pow,←div_eq_inv_mul] at z
  exact z

theorem heads (r : Remaining) (rows : FieldRows h r) (nt : torque h≠0) :
    Tiny h (4*W h*X h-4*W h^2+2*q68 h+8*(δ (speed h)+speed h^2)
      +(20*W h-16*X h)*speed h+8*speed h^2-12*realInclusion m.a*uA h) ∧
    Tiny h (26*W h*speed h-(10*W h^2+2*q68 h)-20*realInclusion m.a*uA h) := by
  have p := readHead r nt 2 _ (correctR r rows) testR
  have v := readHead r nt 3 _ (correctShift r rows 2) testH
  rw [headRead,upRRead,Nat.cast_ofNat] at p
  rw [headRead,upHRead,Nat.cast_ofNat] at v
  have c : q68 h=realInclusion m.a*realInclusion m.b := rfl
  rw [c,speedRate,sub_add_cancel]
  constructor
  · convert p using 1
    unfold speed uA
    field_simp [nt]
    <;> ring
  · convert v using 1
    unfold speed uA
    field_simp [nt]
    <;> ring

end LiftAA
end QSR.Integration.Ord.AxisField.Lower
