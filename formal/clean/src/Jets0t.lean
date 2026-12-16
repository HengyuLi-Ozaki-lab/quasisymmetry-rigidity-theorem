import Ops0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

noncomputable def U₀ (h : Ready u m) := k h^2
noncomputable def K₀ (h : Ready u m) := (mass h)^2+(realInclusion m.a)^2
noncomputable def Z₀ (h : Ready u m) := K₀ h/U₀ h

theorem du (h : Ready u m) : δ (U₀ h) = 2*X h*U₀ h := by
  have ne : k h ≠ 0 := inc_ne (curvature_nonzero h)
  unfold U₀ X
  rw [sq,Derivation.leibniz,smul_eq_mul]
  field_simp
  ring

theorem qzero (h : Ready u m) : δ (q68 h) = 0 := by
  unfold q68
  rw [Derivation.leibniz,Derivation.map_algebraMap,Derivation.map_algebraMap,smul_zero,smul_zero,add_zero]

theorem dm (h : Ready u m) :
    δ (mass h) = 2*X h*mass h+U₀ h*δ (W h) := by
  change δ (U₀ h*W h)=2*X h*(U₀ h*W h)+_
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,du]
  ring

theorem dK (h : Ready u m) : δ (K₀ h) = 2*mass h*δ (mass h) := by
  have eq : (realInclusion m.a:K)=algebraMap ℂ K (m.a:ℂ) := rfl
  unfold K₀
  rw [eq,sq,sq,map_add,Derivation.leibniz,Derivation.leibniz δ (algebraMap ℂ K (m.a:ℂ)),Derivation.map_algebraMap]
  simp only [smul_eq_mul]
  ring

theorem readVW (h : Ready u m) : U₀ h*V76 h =
    vw (δ (mass h)) (mass h) (q68 h) (U₀ h) (X h) := by
  rw [dm]
  change U₀ h*(U₀ h*(q68 h+W h^2+δ (W h)))=
    vw (2*X h*(U₀ h*W h)+U₀ h*δ (W h)) (U₀ h*W h) (q68 h) (U₀ h) (X h)
  unfold vw
  ring

theorem twoD : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)

theorem readPW (h : Ready u m) : U₀ h*δ (V76 h) =
    pw (δ (mass h)) (δ (δ (mass h))) (mass h) (q68 h) (δ (X h)) (U₀ h) (X h) := by
  let J := congrArg (fun z=>δ z) (readVW h)
  dsimp only at J
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,du,mul_comm (V76 h),mul_assoc _ _ (V76 h), readVW] at J
  unfold vw at J
  simp only [sq,Derivation.leibniz,smul_eq_mul,map_add,map_sub,du,qzero,twoD] at J
  unfold pw
  linear_combination J

theorem readQW (h : Ready u m) : U₀ h*δ (δ (V76 h)) =
    qw (δ (mass h)) (δ (δ (mass h))) (δ (δ (δ (mass h)))) (mass h)
      (q68 h) (δ (X h)) (δ (δ (X h))) (U₀ h) (X h) := by
  have J := congrArg (fun z=>δ z) (readPW h)
  dsimp only at J
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,du,mul_comm (δ (V76 h)),mul_assoc _ _ (δ (V76 h)),readPW] at J
  unfold pw at J
  simp only [sq,Derivation.leibniz,smul_eq_mul,map_add,map_sub,du,qzero,twoD] at J
  unfold qw
  linear_combination J

end QSR.Integration.Ord.AxisField.Lower.Time0t

