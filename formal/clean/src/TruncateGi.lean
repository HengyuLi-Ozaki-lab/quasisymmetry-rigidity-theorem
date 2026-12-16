import FinalGh
import FinalStc

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGi
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {w : ResidueField O}

noncomputable def coord (n : ℕ) : Term55 :=
  if n=0 then .pow (.inv (.atom 0)) 2 else if n≤15 then .atom (n+1)
  else if n≤21 then .atom (n+25)
  else if n≤25 then .atom (n+30)
  else .atom 56

noncomputable def source (h : Ready u m) (r : Remaining) (row : Expr68) : K :=
  readW0q h r (row.term coord)

noncomputable def trial (row : Expr68) (d : ℕ) (v : PackT.Data) :=
  SmallAB.test 0 0 0 ((runCode (.mul (.pow (.atom 0) 10) (row.term coord))).plus
    ((runCode (.pow (.atom 0) d)).mul v).neg)

theorem small_reading (r : Remaining) (g : Time0u.Base h O co w)
    (mt : torque h ∈ O) (row : Expr68) (d : ℕ) {v : PackT.Data}
    (val : Correct (symbolW0q h r) 0 v) (ok : trial row d v=true) :
    Reduces O (k h^10*source h r row) 0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have sk : Reduces O (k h)⁻¹ 0 :=
    (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact g.out)
  have z : (k h)⁻¹*1*k h=1 := by rw [mul_one,inv_mul_cancel₀ nk]
  have b := SmallAB.physical r g.tng co (as_member g.shear) sk O.one_mem z (q:=0)
    (by rw [pow_zero,mul_one,one_mul];exact mt)
  have p := (runCode_spec h r (.mul (.pow (.atom 0) 10) (row.term coord))).plus
    (((runCode_spec h r (.pow (.atom 0) d)).mul val).neg)
  rw [mul_zero,neg_zero,add_zero] at p
  have h0 := b.transfer p ok
  rw [pow_zero,pow_zero,one_mul,one_mul] at h0
  exact h0

end QSR.Integration.Ord.AxisField.Lower.FastGi
