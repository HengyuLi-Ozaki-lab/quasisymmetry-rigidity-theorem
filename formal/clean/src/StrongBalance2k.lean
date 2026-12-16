import Jets2k
import Prepare2k
import StrongP2k
import StrongH2k
import StrongG2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {s : ℂ} {P x y : K} {t : ResidueField O}

theorem strongBalance2k (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η) (hx : η*X h=1)
    (hw : W h∈O) (hu : U h∈O) (ht : Reduces O (η*k h^2) t) (nt : t≠0)
    (sq : s^2= -4*(m.a:ℂ)^2) (mz : z2g h s∈intrinsic h) (iz : z2g h s∈O)
    (nz : z2g h s≠0)
    (hp : P=η^2*δ (X h)) (de : δ η = -P)
    (ex : x=η*δ P-v2k P) (ey : y=P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)) :
    δ (W h) ∈ O ∧
    (firstP2j (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (η*k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) P (f2k P x) (j2k P x (η*δ x)) (algebraMap ℂ K s) (z2g h s) (z2g h s*d2k P y) (z2g h s*g2k P x y (η*δ y)) (z2g h s*i2k P x y (η*δ x) (η*δ y) (η*δ (η*δ y))) +
      η*forceP2j (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (η*k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) P (f2k P x) (j2k P x (η*δ x)) (algebraMap ℂ K s) (z2g h s) (z2g h s*d2k P y) (z2g h s*g2k P x y (η*δ y)) (z2g h s*i2k P x y (η*δ x) (η*δ y) (η*δ (η*δ y))))/η^2∈O ∧
    (firstH2j (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (η*k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) P (f2k P x) (j2k P x (η*δ x)) (algebraMap ℂ K s) (z2g h s) (z2g h s*d2k P y) (z2g h s*g2k P x y (η*δ y)) (z2g h s*i2k P x y (η*δ x) (η*δ y) (η*δ (η*δ y))) +
      η*forceH2j (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (η*k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) P (f2k P x) (j2k P x (η*δ x)) (algebraMap ℂ K s) (z2g h s) (z2g h s*d2k P y) (z2g h s*g2k P x y (η*δ y)) (z2g h s*i2k P x y (η*δ x) (η*δ y) (η*δ (η*δ y))))/η^2∈O ∧
    (firstG2j (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (η*k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) P (f2k P x) (j2k P x (η*δ x)) (algebraMap ℂ K s) (z2g h s) (z2g h s*d2k P y) (z2g h s*g2k P x y (η*δ y)) (z2g h s*i2k P x y (η*δ x) (η*δ y) (η*δ (η*δ y))) +
      η*forceG2j (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (W h) (η*k h^2) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) P (f2k P x) (j2k P x (η*δ x)) (algebraMap ℂ K s) (z2g h s) (z2g h s*d2k P y) (z2g h s*g2k P x y (η*δ y)) (z2g h s*i2k P x y (η*δ x) (η*δ y) (η*δ (η*δ y))))/η^2∈O := by
  obtain ⟨dw,σ,e,C,e10,e11,e12,es,e15,e16,e17,e18⟩ := prepare2k r co g hx hw ht nt sq mz iz
  obtain ⟨f,j⟩ := actualX2k hp de ex
  obtain ⟨u₁,u₂,u₃⟩ := actualZ2k nz de ex ey
  refine ⟨dw,?_,?_,?_⟩
  · have a := strongP2k r rows co st g hw hu (as_member ht) C e
    rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,←hp,e11,e12,es,e15,e16,e17,e18,f,j,u₁,u₂,u₃] at a
    exact a
  · have a := strongH2k r rows co st g hw hu (as_member ht) C e
    rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,←hp,e11,e12,es,e15,e16,e17,e18,f,j,u₁,u₂,u₃] at a
    exact a
  · have a := strongG2k r rows co st g hw hu (as_member ht) C e
    rw [C.a,C.b,C.lam,C.w,C.t,C.c5,C.c6,C.c7,C.c8,e10,←hp,e11,e12,es,e15,e16,e17,e18,f,j,u₁,u₂,u₃] at a
    exact a

end QSR.Integration.Ord.AxisField.Lower
