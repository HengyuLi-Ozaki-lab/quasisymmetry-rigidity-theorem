import GainW0p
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

theorem defectW0p (g : MovingW0j h O e 1) {p S v b : K}
    (mp : p∈intrinsic h) (ms : S∈intrinsic h) (mv : v∈intrinsic h)
    (iS : S∈O) (iv : v∈O) (pd : δ v∈O) (ds : δ S∈O)
    (d : (8*S-6*b)/e∈O)
    (f : (e^2*δ (δ p)+2*(e*δ p)+2*p-S*v)/e∈O) :
    (8*p-3*b*v)/e∈O ∧ δ p∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have ne := g.ne
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have half := (Reduces.one O).div two two_ne_zero
  have c4 : (4:K)∈O := natCast_mem O.toSubring 4
  have d2 : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  let w := S*v
  have mw : w∈intrinsic h := mul_mem ms mv
  have dw : δ w∈O := by
    rw [show w=S*v from rfl,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact O.toSubring.add_mem (O.toSubring.mul_mem iS pd) (O.toSubring.mul_mem iv ds)
  have ddw := (vanishJetsW0o g (intrinsic_stable h _ mw) dw).1
  have mz : 2*p-w∈intrinsic h := sub_mem (mul_mem (natCast_mem (intrinsic h) 2) mp) mw
  have z : (2*p-w)/e∈O := by
    apply gainW0p g mz
    have i := O.toSubring.sub_mem (O.toSubring.mul_mem (as_member two) f)
      (O.toSubring.add_mem (as_member ddw) (O.toSubring.mul_mem (as_member two) dw))
    change (e^2*δ (δ (2*p-w))+2*(e*δ (2*p-w))+2*(2*p-w))/e∈O
    change 2*((e^2*δ (δ p)+2*(e*δ p)+2*p-w)/e)-(e*δ (δ w)+2*δ w)∈O at i
    convert i using 1
    simp only [map_sub,Derivation.leibniz,d2,smul_eq_mul,mul_zero,add_zero]
    field_simp <;> ring
  constructor
  · convert O.toSubring.add_mem (O.toSubring.mul_mem c4 z)
      (O.toSubring.mul_mem (as_member half) (O.toSubring.mul_mem d iv)) using 1
    unfold w
    ring
  · have dz := deltaW0p g mz z
    simp only [map_sub,Derivation.leibniz,d2,smul_eq_mul,mul_zero,add_zero] at dz
    convert O.toSubring.mul_mem (as_member half) (O.toSubring.add_mem dz dw) using 1
    ring

end QSR.Integration.Ord.AxisField.Lower
