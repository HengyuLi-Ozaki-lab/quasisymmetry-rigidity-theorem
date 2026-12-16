import Final0x

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Time0s EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 120000000
set_option maxRecDepth 165000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O} {w : ResidueField O}

/-- 0 = 1/k, 1..14 constants, 15 = W, 16..19 = X jets,
20..23 = physical torsion jets divided by k. -/
noncomputable def coord (n : ℕ) : Term55 :=
  if n=0 then .inv (.atom 0) else if n≤14 then .atom (n+1)
  else if n≤19 then .atom (n+26)
  else if n≤22 then .div (.atom (n+32)) (.atom 0)
  else .div (.atom 55) (.atom 0)

noncomputable def rawForm (row : Expr68) (d : ℕ) : Term55 :=
  .mul (.pow (.atom 0) (d+1)) (row.term coord)

noncomputable def source (h : Ready u m) (r : Remaining) (row : Expr68) : K :=
  readW0q h r (row.term coord)

noncomputable def trial (row : Expr68) (d : ℕ) (v : PackT.Data) :=
  SmallAB.test 1 d d ((runCode (rawForm row d)).plus v.neg)

theorem small_reading (r : Remaining) (g : Time0u.Base h O co w)
    (mt : torque h/k h ∈ O) (row : Expr68) (d : ℕ) {v : PackT.Data}
    (val : Correct (symbolW0q h r) 0 v) (ok : trial row d v=true) :
    Reduces O (k h*source h r row) 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have sk : Reduces O (k h)⁻¹ 0 :=
    (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact g.out)
  have z : (k h)⁻¹*1*k h=1 := by rw [mul_one,inv_mul_cancel₀ nk]
  have b := SmallAB.physical r g.tng co (as_member g.shear) sk O.one_mem z (q:=1)
    (by rw [pow_one,mul_one,←div_eq_inv_mul];exact mt)
  have p := (runCode_spec h r (rawForm row d)).plus val.neg
  rw [neg_zero,add_zero] at p
  have h0 := b.transfer p ok
  rw [one_pow,mul_one] at h0
  change Reduces O ((k h)⁻¹^d*(k h^(d+1)*source h r row)) 0 at h0
  rw [pow_succ,mul_assoc (k h^d),inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at h0
  exact h0

noncomputable def hProof : PackT.Data :=
  (runCode (.mul (.lit 4) (.pow (.atom 2) 2))).mul (shiftedH 3)

theorem h_ok (r : Remaining) (rows : FieldRows h r) : Correct (symbolW0q h r) 0 hProof := by
  have z := (runCode_spec h r (.mul (.lit 4) (.pow (.atom 2) 2))).mul (correctShift r rows 3)
  rw [mul_zero] at z
  exact z

noncomputable def gProof : PackT.Data :=
  (PackT.Data.atom 2).mul Fast0w.dual

theorem g_ok (r : Remaining) (rows : FieldRows h r) : Correct (symbolW0q h r) 0 gProof := by
  have z := (PackT.Correct.atom (symbolW0q h r) 2).mul (Fast0w.dualCorrect r rows)
  rw [mul_zero] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.FastGe
