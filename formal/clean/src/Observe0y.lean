import Rate0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bound0y
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

def speedY (h : Ready u m) := δ (mass h)/mass h

def adjust (h : Ready u m) (r : Remaining) :=
  U₀ h * (speedY h-realInclusion (diff m r)*W h)

def correct (h : Ready u m) :=
  traceTerm h - mass h*δ (traceTerm h)/δ (mass h)

def remove (h : Ready u m) :=
  correct h - 2*mass h*δ (correct h)/δ (mass h)

theorem adjust_mem (h : Ready u m) (r : Remaining) : adjust h r∈intrinsic h :=
  mul_mem (u_mem h) (sub_mem (div_mem (intrinsic_stable h _ (mass_mem h)) (mass_mem h))
    (mul_mem ((intrinsic h).algebraMap_mem (diff m r:ℂ)) (w_mem h)))

theorem correct_mem (h : Ready u m) : correct h∈intrinsic h := by
  have y := mass_mem h
  have dy := intrinsic_stable h _ y
  have hh : traceTerm h∈intrinsic h := div_mem (pow_mem y 2) dy
  exact sub_mem hh (div_mem (mul_mem y (intrinsic_stable h _ hh)) dy)

theorem adjust_eq (nw : W h≠0) (r : Remaining) :
    adjust h r=A h r+F h/W h := by
  have nu : U₀ h≠0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  unfold adjust speedY A F
  rw [dm]
  change U₀ h*((2*X h*(U₀ h*W h)+U₀ h*δ (W h))/(U₀ h*W h)-_) = _
  field_simp
  ring

theorem adjust_rate (h : Ready u m) (r : Remaining) :
    U₀ h*δ (speedY h)=realInclusion (diff m r)*F h+
      δ (adjust h r)-2*X h*adjust h r := by
  have dc : δ (realInclusion (diff m r))=0 := Derivation.map_algebraMap δ (diff m r:ℂ)
  unfold adjust F
  rw [Derivation.leibniz,du,map_sub,Derivation.leibniz,dc]
  simp only [smul_eq_mul]
  ring

theorem trace_eq (h : Ready u m) (nt : speedY h≠0) :
    correct h = W h*(U₀ h*δ (speedY h))/(speedY h)^3 := by
  have t : traceTerm h=mass h*(speedY h)⁻¹ := by
    unfold traceTerm speedY
    rw [inv_div]
    ring
  have val : mass h*δ (traceTerm h)/δ (mass h)=(speedY h)⁻¹*δ (traceTerm h) := by
    rw [speedY,inv_div]
    ring
  have q : δ (mass h)=speedY h*mass h := (div_mul_cancel₀ _ (div_ne_zero_iff.mp nt).2).symm
  rw [correct,val,t,Derivation.leibniz,Derivation.leibniz_inv,q]
  simp only [smul_eq_mul]
  rw [show mass h=U₀ h*W h from rfl]
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower.Bound0y
