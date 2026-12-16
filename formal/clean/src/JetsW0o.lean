import SlopeN1q
import ClockN1q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {e : K}

theorem xjetsW0o (g : MovingW0j h O e 1) {x : ResidueField O}
    (rx : Reduces O (corrN1q h e/e) x) :
    Reduces O ((e^3*δ (δ (X h))-2)/e) (3*x) ∧
    Reduces O ((e^4*δ (δ (δ (X h)))-6)/e) (12*x) := by
  have ne := g.ne
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := lo (first_coords h).2.2.2
  have mc : corrN1q h e∈intrinsic h := sub_mem
    (mul_mem (pow_mem g.me 2) (intrinsic_stable h _ mx)) (one_mem _)
  have mm : e^3*δ (δ (X h))-2∈intrinsic h :=
    sub_mem (mul_mem (pow_mem g.me 3) (intrinsic_stable h _ (intrinsic_stable h _ mx)))
      (natCast_mem (intrinsic h) 2)
  have l := (xjetsW1i h g.still g.me g.ne g.one g.de).1
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using g.co.specialize (3:ℂ)
  have dr := scaledN1q g g.me ne (ratesN1q g).1 mc rx
  rw [(clockN1q g).2] at dr
  have rm : Reduces O ((e^3*δ (δ (X h))-2)/e) (3*x) := by
    convert dr.add ((two.mul (l.add (Reduces.one O))).mul rx) using 1
    · unfold corrN1q
      ring
    · ring
  have dm := scaledN1q g g.me ne (ratesN1q g).1 mm rm
  have de : δ e = -e^2*δ (X h) := by
    rw [eq_inv_of_mul_eq_one_left g.one,Derivation.leibniz_inv,smul_eq_mul]
  have d2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  rw [map_sub,d2,sub_zero,Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 3-1=2 by decide,de] at dm
  refine ⟨rm,?_⟩
  convert dm.add (three.mul ((l.mul rm).add (two.mul rx))) using 1
  · unfold corrN1q
    ring
  · ring

end QSR.Integration.Ord.AxisField.Lower
