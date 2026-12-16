import Witness2x
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.First2z
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

def P (h : Ready u m) := (X h)⁻¹^2 * δ (X h)
def offset (h : Ready u m) (s : ℂ) := (centre h s-2)/amp h s
def forcing (h : Ready u m) (s : ℂ) :=
  ((X h)⁻¹*δ (centre h s) - (2-centre h s)*centre h s - P h*shift h s/4)/amp h s

theorem amp_flow (h : Ready u m) (s : ℂ) (nz : z2g h s≠0) :
    (X h)⁻¹*δ (amp h s) = (centre h s-2*P h)*amp h s := by
  unfold First2x.amp First2x.centre P
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv,
    Derivation.map_algebraMap, Derivation.leibniz, Derivation.leibniz_inv]
  simp only [smul_eq_mul, mul_zero, add_zero]
  linear_combination -((X h)⁻¹^2 * δ (z2g h s) * (algebraMap ℂ K s)⁻¹) *
    (inv_mul_cancel₀ nz)

theorem mem_offset (h : Ready u m) (s : ℂ) (mz : z2g h s ∈ intrinsic h) :
    offset h s ∈ intrinsic h := by
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have x := low (first_coords h).2.2.2
  have mx := inv_mem x
  have q : centre h s ∈ intrinsic h :=
    add_mem (mul_mem (pow_mem mx 2) (intrinsic_stable h _ x))
      (mul_mem (mul_mem (inv_mem mz) mx) (intrinsic_stable h _ mz))
  have two : (2:K) ∈ intrinsic h := by simpa using natCast_mem (intrinsic h) 2
  exact div_mem (sub_mem q two) (div_mem (mul_mem mx mz) ((intrinsic h).algebraMap_mem s))

theorem drift (h : Ready u m) (s : ℂ) (nz : z2g h s≠0) (na : amp h s ≠ 0) :
    (X h)⁻¹*δ (offset h s) =
      (2*P h-2*centre h s)*offset h s+P h*(shift h s/amp h s)/4+forcing h s := by
  have rel : offset h s * amp h s = centre h s - 2 := div_mul_cancel₀ _ na
  have d := congrArg (fun x => (X h)⁻¹*δ x) rel
  dsimp only at d
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub] at d
  have two : δ (2:K)=0 := by simpa using δ.map_natCast 2
  rw [two,sub_zero] at d
  have newton := amp_flow h s nz
  unfold forcing
  apply mul_right_cancel₀ na
  rw [add_mul,add_mul,div_mul_cancel₀ _ na]
  have hq := div_mul_cancel₀ (shift h s) na
  linear_combination d - offset h s * newton + (centre h s) * rel - P h / 4 * hq

end QSR.Integration.Ord.AxisField.Lower.First2z
