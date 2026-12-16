import Face81
import Norm81
import Poly81
import Low81
import Vanish81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

set_option maxHeartbeats 40000000 in
theorem read_top81 : read55 h r top81 =
    poly81 (realInclusion m.a) (realInclusion m.b) (W h) (realInclusion m.lam)
      (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (hor81 h 0) (S74 h) (hor81 h 1) (ver81 h 1) (hor81 h 2) (ver81 h 2)
      (hor81 h 3) (ver81 h 3) (hor81 h 4) (ver81 h 4) := by
  obtain ⟨s,_,w,_⟩ := readS74 h r
  rw [← s,← w]
  rfl

theorem top_zero81 {w v b : ResidueField O} (rows : FieldRows h r)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (hb : Reduces O ((X h)⁻¹/(k h)⁻¹^2) b) (nb : b ≠ 0)
    (sm : Reduces O (η / (k h)⁻¹^2) 0)
    (cert : check81 10 4 (runCode rem81) = true) :
    Reduces O (η^4 * read55 h r top81) 0 := by
  have slots := slots81 h r co st g hw hu nx hb nb
  have q := low81 h r co st sm slots 10 4 rem81 cert
  change Reduces O ((k h)⁻¹^10*η^4*((6*(realInclusion m.a)^2)*read55 h r syn81 -
    (k h)^10*read55 h r top81)) 0 at q
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [vanish81 h r rows,mul_zero,zero_sub,mul_neg] at q
  have out := q.neg
  rw [neg_neg,neg_zero,show (k h)⁻¹^10*η^4*((k h)^10*read55 h r top81) =
    ((k h)⁻¹*k h)^10*(η^4*read55 h r top81) by ring,inv_mul_cancel₀ nk,one_pow,one_mul] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
