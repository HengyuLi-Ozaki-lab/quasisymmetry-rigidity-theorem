import ModelAR
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
open TestAL RawAP


variable {ξ L J H A C D : ResidueField O}

theorem rateInverse {x d : ResidueField O} (nx : x ≠ 0)
    (pa : Pair74 h O η 1 x (d*x)) : Pair74 h O η 1 x⁻¹ ((-d)*x⁻¹) := by
  have one : Pair74 h O η 1 1 0 := by simpa using CubicI.pn h O η 1
  convert divPair79 one pa nx using 1 <;> field_simp <;> ring

theorem slopeXi (co : ConstantsIn O) (hn : n ≠ 0)
    (dn : Pair74 h O η 1 n ((2-n)*n))
    (dz : Pair74 h O η 1 (4*n^2*ξ) ((2-n)*(4*n^2*ξ)-mu n t w L)) :
    Pair74 h O η 1 ξ ((n-2)*ξ-mu n t w L/(4*n^2)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have e : Pair74 h O η 1 (4*n^2) (2*(2-n)*(4*n^2)) := by
    convert Pair74.num 4 (dn.times dn) using 1 <;> push_cast <;> ring
  convert divPair79 dz e (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) using 1 <;> field_simp <;> ring

theorem rateApply (g : Tangent69 h O η) {x : K} {v d : ResidueField O}
    (mx : x∈intrinsic h) (rv : Reduces O x v)
    (pa : Pair74 h O η 1 v d) : Reduces O (η*δ x) d := by
  simpa only [one_mul] using replace2g g pa mx (by rwa [one_mul])

end QSR.Integration.Ord.AxisField.Lower.JointAR
