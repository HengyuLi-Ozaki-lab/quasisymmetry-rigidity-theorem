import FinalHd
import FinalFastTl
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MotionHc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT Spectrum0x Time0s Time0t EndW0r FaceZ LinearTk 
open Set Filter
open scoped Topology
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ p : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {r : Remaining} {c₀ θ : ℝ}

noncomputable def top (h : Ready u m) (c₀ θ : ℝ) : K :=
  2*U₀ h*(P h+2*realInclusion θ)+realInclusion c₀*(2*mass h+realInclusion c₀)

theorem core (defD : pred h=realInclusion c₀)
    (massD : δ (mass h)= -2*q68 h*U₀ h+realInclusion (3/2)*P h+realInclusion θ) :
    k h*δ (top h c₀ θ)-3*top h c₀ θ*δ (k h)= -6*realInclusion c₀*k h*(δ (k h))^2 := by
  have dr (v : ℝ) : δ (realInclusion v) = 0 := Derivation.map_algebraMap δ (v:ℂ)
  have dk : δ (U₀ h)=2*k h*δ (k h) := by
    rw [U₀,sq,Derivation.leibniz,smul_eq_mul]
    ring
  have e := Finite0an.conicRate h
  rw [dk] at e
  delta pred at defD
  rw [dk] at defD
  rw [map_div₀,map_ofNat,map_ofNat] at massD
  unfold top
  simp only [map_add,Derivation.leibniz,dr,Time0t.twoD,dk,smul_eq_mul]
  unfold U₀ at e massD ⊢
  linear_combination
    -2*k h*e + (3*realInclusion c₀*δ (k h)-2*k h*δ (mass h))*defD +
      4*k h^2*δ (k h)*massD

theorem frozen (defD : pred h=realInclusion c₀)
    (massD : δ (mass h)= -2*q68 h*U₀ h+realInclusion (3/2)*P h+realInclusion θ)
    (zero : c₀=0) : δ ((P h+realInclusion (2*θ))^2/U₀ h) = 0 := by
  subst c₀
  have nc : U₀ h≠0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  have d := Finite0an.conicRate h
  delta pred at defD
  rw [map_zero,sub_eq_zero] at defD
  rw [map_div₀,map_ofNat,map_ofNat] at massD
  rw [massD,defD] at d
  have h0 : U₀ h*δ (P h)=mass h*(P h+realInclusion (2*θ)) := by
    rw [map_mul,map_ofNat]
    linear_combination -d
  let A := P h+realInclusion (2*θ)
  have da : δ A = δ (P h) := by
    unfold A
    rw [map_add,show δ (realInclusion (2*θ))=0 from
      Derivation.map_algebraMap δ (↑(2*θ):ℂ),add_zero]
  have ds : δ (A^2) = 2*A*δ (P h) := by
    rw [sq,Derivation.leibniz,smul_eq_mul,da]
    ring
  have dg := congrArg δ (div_mul_cancel₀ (A^2) nc)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,ds,defD] at dg
  change δ (A^2 / U₀ h) = 0
  apply mul_left_cancel₀ nc
  apply mul_left_cancel₀ nc
  change U₀ h*δ (P h)=mass h*A at h0
  linear_combination U₀ h*dg + 2*A*h0 - 2*mass h*(div_mul_cancel₀ (A^2) nc)

end QSR.Integration.Ord.AxisField.Lower.MotionHc
