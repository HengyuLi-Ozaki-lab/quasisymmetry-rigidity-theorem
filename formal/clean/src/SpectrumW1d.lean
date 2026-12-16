import EigenW1d
import SubW1d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B₀ u₀ : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
    {h : Ready u₀ m} {O : ValuationSubring K} {η : K}
variable {a b k j U J N A B : ResidueField O}
theorem specW1d (co : ConstantsIn O) (bd : ∀ z ∈ intrinsic h, η * δ z / z ∈ O)
    (pa : EigW1d h O η 0 a) (pu : EigW1d h O η 0 U)
    (pj : EigW1d h O η 2 J) (pn : EigW1d h O η 4 N)
    (pA : EigW1d h O η (-B) A) (pB : EigW1d h O η (-B-2) B)
    (rel : B=3*A-2) (non : N ≠ 0) (eq : QW1d a U J N A B) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have sa := pa.product pa (c:=0) (by ring)
  have su := pu.product pu (c:=0) (by ring)
  have ac := sa.product su (c:=0) (by ring)
  have af := ac.product su (c:=0) (by ring)
  have L := pj.product (((ac.product pu (c:=0) (by ring))).plus
    ((sa.product pu (c:=0) (by ring)).n 4)) (c:=2) (by ring)
  have c0 := ((af.n 54).minus.plus (ac.n 1584)).plus (sa.n 7200)
  have c1 := ((af.n 171).plus (ac.n 1920).minus).plus (sa.n 10416).minus
  have c2 := ((af.n 96).minus.plus (ac.n 768)).plus (sa.n 4608)
  have c3 := ((af.n 15).plus (ac.n 96).minus).plus (sa.n 624).minus
  have a3 := pA.cube
  have b3 := pB.cube
  have a2b := (pA.product pA rfl).product pB rfl
  have ab2 := (pB.product pB rfl).product pA rfl
  have r0 := (b3.product c3 (c:=3*(-B)-6) (by ring))
  have r1 := (ab2.product c2 (c:=3*(-B)-4) (by ring))
  have r2 := (((a2b.product c1 (c:=3*(-B)-2) (by ring)).plus ((ab2.product L (c:=3*(-B)-2) (by ring)).n 39).minus).plus ((b3.product pn (c:=3*(-B)-2) (by ring)).n 96).minus)
  have r3 := (((a3.product c0 (c:=3*(-B)) (by ring)).plus ((a2b.product L (c:=3*(-B)) (by ring)).n 234)).plus ((ab2.product pn (c:=3*(-B)) (by ring)).n 1056))
  have r4 := (((a3.product L (c:=3*(-B)+2) (by ring)).n 351).minus.plus ((a2b.product pn (c:=3*(-B)+2) (by ring)).n 3888).minus)
  have r5 := ((a3.product pn (c:=3*(-B)+4) (by ring)).n 4608)
  unfold QW1d at eq
  have van := eigDropW1d bd r0 r1 r2 r3 r4 r5 (by
    simp only [Nat.cast_ofNat]
    linear_combination eq) co
  simp only [Nat.cast_ofNat] at van
  have z : A=0 := by
    by_contra ne
    exact mul_ne_zero (show (4608:ResidueField O) ≠ 0 by norm_num)
      (mul_ne_zero (pow_ne_zero 3 ne) non) van
  rw [rel,z] at eq
  unfold EigW1d at c3 pn
  have d := EigW1d.kill bd ((pn.num 96).add (negPair74 c3)) (by
    simp only [Nat.cast_ofNat]
    apply mul_left_cancel₀ (show (8:ResidueField O) ≠ 0 by norm_num)
    linear_combination eq)
  simp only [Nat.cast_ofNat,zero_mul,neg_zero,add_zero] at d
  exact mul_ne_zero (show (96:ResidueField O) ≠ 0 by norm_num)
    (mul_ne_zero (show (4:ResidueField O) ≠ 0 by norm_num) non) d

end QSR.Integration.Ord.AxisField.Lower
