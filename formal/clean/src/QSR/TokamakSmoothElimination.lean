import QSR.TokamakSmoothProfiles

/-! Elimination of angular pressure and angular parallel current by the actual smooth
profiles. The remaining zeroth-order terms are explicit covectors applied to U. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination QSR.FluxTransport QSR.Rotation
open QSR.VacuumRank QSR.RotationCurl QSR.RotationVariation Matrix Set Filter Function Metric
open scoped ContDiff Topology

def tokamakProfileSlope (B : Field) (H : ℝ) (P : Plane → ℝ) (e : Plane) (x : V) : ℝ :=
  fderiv ℝ P (tokamakMagneticObservations B H x) e

def tokamakPhysicalDenominator (B : Field) (H : ℝ) (P : Plane → ℝ) (x : V) : ℝ :=
  denominator (tokamakProfileSlope B H P (1,0) x) (tokamakProfileSlope B H P (0,1) x)
    (alongB B x) (strength B x)

def tokamakEliminationAlpha (B : Field) (H : ℝ) (P : Plane → ℝ) (x : V) : ℝ :=
  tokamakProfileSlope B H P (0,1) x / tokamakPhysicalDenominator B H P x

def tokamakProfileMultiplier (B : Field) (H : ℝ) (L : Plane → ℝ) (x : V) : ℝ :=
  2 * tokamakProfileSlope B H L (1,0) x +
    tokamakProfileSlope B H L (0,1) x * alongB B x / strength B x

def tokamakEliminationEta (B : Field) (H : ℝ) (P L : Plane → ℝ) (x : V) : ℝ :=
  tokamakProfileSlope B H L (0,1) x - tokamakProfileMultiplier B H L x * tokamakEliminationAlpha B H P x

def tokamakProfileCovector (B : Field) (p : Scalar) (H : ℝ) (L : Plane → ℝ) (x : V) : V →L[ℝ] ℝ :=
  (2 * tokamakProfileSlope B H L (1,0) x) • dotCLM (B x) +
    tokamakProfileSlope B H L (0,1) x • (fderiv ℝ (strength B) x + (2:ℝ) • fderiv ℝ p x)

def tokamakEliminationM (B : Field) (p : Scalar) (H : ℝ) (P : Plane → ℝ) (x : V) : V →L[ℝ] ℝ :=
  (tokamakPhysicalDenominator B H P x)⁻¹ • tokamakProfileCovector B p H P x

def tokamakEliminationN (B : Field) (p : Scalar) (H : ℝ) (P L : Plane → ℝ) (x : V) : V →L[ℝ] ℝ :=
  tokamakProfileCovector B p H L x - tokamakProfileMultiplier B H L x • tokamakEliminationM B p H P x

theorem tokamak_physical_denominator_eq (B : Field) (H : ℝ) (P : Plane → ℝ) (x : V) :
    tokamakPhysicalDenominator B H P x = tokamakProfileDenominator P H (tokamakMagneticObservations B H x) := by
  simp [tokamakPhysicalDenominator,tokamakProfileDenominator,tokamakProfileSlope,tokamakMagneticObservations]

private theorem corrected_label_action {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hx : x ∈ Ω) (a o : V) {ph pg : ℝ}
    (dp : fderiv ℝ p x = ph • fderiv ℝ (strength B) x + pg • fderiv ℝ (alongB B) x) :
    let X := K a o
    let U := corrected X B p
    let s := scalarVariation X B p
    act X (alongB B) x = act U (strength B) x - (act X p x / strength B x) * alongB B x +
      act B s x + 2 * act U p x := by
  intro X U s
  have sb := smoothAt_of_near he.smoothB (subset_closure hx)
  have hh := (data_smooth sb).1
  have sp := smoothAt_of_near he.smoothP (subset_closure hx)
  have sd : ContDiffAt ℝ ∞ X x :=
    (crossCLM a).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  have hgit := commutator (sd.differentiableAt (by simp)) (sb.differentiableAt (by simp))
    (hh.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
  have hkg : act X (alongB B) x = act (variation X B) (strength B) x + act B (act X (strength B)) x := hgit
  have corr : act U (strength B) x = act (variation X B) (strength B) x +
      (act X p x / strength B x) * alongB B x := by
    change fderiv ℝ (strength B) x (_ + _ • _) = _
    rw [map_add,map_smul]; rfl
  have byp := (pressure_elimination ho he hx a o ph pg dp).1
  have dh : DifferentiableAt ℝ (act X (strength B)) x :=
    ((hh.fderiv_right (m := ∞) (by simp)).clm_apply sd).differentiableAt (by simp)
  have dy : DifferentiableAt ℝ (act X p) x :=
    ((sp.fderiv_right (m := ∞) (by simp)).clm_apply sd).differentiableAt (by simp)
  have bs : act B s x = act B (act X (strength B)) x + 2 * act B (act X p) x := by
    change fderiv ℝ (fun z => act X (strength B) z + 2 * act X p z) x (B x) = _
    rw [fderiv_add dh (dy.const_mul 2),fderiv_const_mul dy]
    rfl
  change act B (act X p) x = -act U p x at byp
  linarith

/-- These coefficients retain the same two profiles for every choice of rotation. -/
theorem tokamak_smooth_elimination_at {Ω : Set V} {B : Field} {p : Scalar} {x : V}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hx : x ∈ Ω) {H : ℝ} {P L : Plane → ℝ}
    (sp : ContDiffAt ℝ ∞ P (tokamakMagneticObservations B H x))
    (sl : ContDiffAt ℝ ∞ L (tokamakMagneticObservations B H x))
    (positive : 0 < tokamakPhysicalDenominator B H P x)
    (pres : p =ᶠ[𝓝 x] P ∘ tokamakMagneticObservations B H)
    (ratio : currentRatio B =ᶠ[𝓝 x] L ∘ tokamakMagneticObservations B H) (a o : V) :
    let X := K a o
    let U := corrected X B p
    let s := scalarVariation X B p
    act X p x = tokamakEliminationAlpha B H P x * act B s x + tokamakEliminationM B p H P x (U x) ∧
    act X (currentRatio B) x = tokamakEliminationEta B H P L x * act B s x + tokamakEliminationN B p H P L x (U x) := by
  intro X U s
  let ph := tokamakProfileSlope B H P (1,0) x
  let pg := tokamakProfileSlope B H P (0,1) x
  let lh := tokamakProfileSlope B H L (1,0) x
  let lg := tokamakProfileSlope B H L (0,1) x
  let h := strength B x
  let g := alongB B x
  let D := tokamakPhysicalDenominator B H P x
  have dp : fderiv ℝ p x = ph • fderiv ℝ (strength B) x + pg • fderiv ℝ (alongB B) x :=
    tokamak_profile_differential he (subset_closure hx) (sp.differentiableAt (by simp)) pres
  have dl := tokamak_profile_differential he (subset_closure hx) (sl.differentiableAt (by simp)) ratio
  have lrot : act X (currentRatio B) x = lh * act X (strength B) x + lg * act X (alongB B) x := DFunLike.congr_fun dl (X x)
  have dY : D * act X p x = ph * s x + pg * (act B s x + act U (strength B) x + 2 * act U p x) :=
    (pressure_elimination ho he hx a o ph pg dp).2
  have scalar : s x = 2 * (B x ⬝ᵥ U x) := scalar_eq_dot he hx a o
  have Dn : D ≠ 0 := positive.ne'
  have Y : act X p x = tokamakEliminationAlpha B H P x * act B s x + tokamakEliminationM B p H P x (U x) := by
    change act X p x = (pg / D) * act B s x + D⁻¹ * ((2 * ph) * (B x ⬝ᵥ U x) +
      pg * (act U (strength B) x + 2 * act U p x))
    rw [scalar] at dY
    field_simp [Dn]
    linarith only [dY]
  refine ⟨Y,?_⟩
  have kg := corrected_label_action ho he hx a o dp
  have tform : act X (strength B) x = s x - 2 * act X p x := by
    change _ = (act X (strength B) x + 2 * act X p x) - 2 * act X p x
    ring
  have direct : act X (currentRatio B) x = lg * act B s x +
      tokamakProfileCovector B p H L x (U x) - tokamakProfileMultiplier B H L x * act X p x := by
    rw [lrot,tform,scalar,kg]
    change _ = lg * act B s x + ((2 * lh) * (B x ⬝ᵥ U x) + lg * (act U (strength B) x + 2 * act U p x)) -
      (2*lh + lg*g/h) * act X p x
    ring
  rw [direct,Y]
  change _ = (lg - tokamakProfileMultiplier B H L x * tokamakEliminationAlpha B H P x) * act B s x +
    (tokamakProfileCovector B p H L x (U x) - tokamakProfileMultiplier B H L x * tokamakEliminationM B p H P x (U x))
  ring

theorem tokamak_elimination_coefficients_smooth {Ω : Set V} {B : Field} {p : Scalar}
    (he : Equilibrium Ω B p) {x : V} (hx : x ∈ closure Ω) {H : ℝ} {P L : Plane → ℝ}
    (sp : ContDiffAt ℝ ∞ P (tokamakMagneticObservations B H x))
    (sl : ContDiffAt ℝ ∞ L (tokamakMagneticObservations B H x))
    (hd : tokamakPhysicalDenominator B H P x ≠ 0) :
    ContDiffAt ℝ ∞ (tokamakEliminationAlpha B H P) x ∧
    ContDiffAt ℝ ∞ (tokamakEliminationEta B H P L) x ∧
    ContDiffAt ℝ ∞ (tokamakEliminationM B p H P) x ∧
    ContDiffAt ℝ ∞ (tokamakEliminationN B p H P L) x := by
  have sb := smoothAt_of_near he.smoothB hx
  have hreg := (data_smooth sb).1
  have greg := (data_smooth sb).2.1
  have pn := smoothAt_of_near he.smoothP hx
  have hn : strength B x ≠ 0 := dotProduct_self_eq_zero.not.mpr (he.nonzero _ hx)
  have obs : ContDiffAt ℝ ∞ (tokamakMagneticObservations B H) x := (hreg.sub contDiffAt_const).prodMk greg
  have slope (f : Plane → ℝ) (hf : ContDiffAt ℝ ∞ f (tokamakMagneticObservations B H x))
      (v : Plane) : ContDiffAt ℝ ∞ (tokamakProfileSlope B H f v) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).comp x obs).clm_apply contDiffAt_const
  have dreg : ContDiffAt ℝ ∞ (tokamakPhysicalDenominator B H P) x :=
    (contDiffAt_const.add (contDiffAt_const.mul (slope P sp (1,0)))).add
      (((slope P sp (0,1)).mul greg).div hreg hn)
  have mult : ContDiffAt ℝ ∞ (tokamakProfileMultiplier B H L) x :=
    (contDiffAt_const.mul (slope L sl (1,0))).add (((slope L sl (0,1)).mul greg).div hreg hn)
  have cov (f : Plane → ℝ) (hf : ContDiffAt ℝ ∞ f (tokamakMagneticObservations B H x)) :
      ContDiffAt ℝ ∞ (tokamakProfileCovector B p H f) x :=
    ((contDiffAt_const.mul (slope f hf (1,0))).smul (dotCLM.contDiff.contDiffAt.comp x sb)).add
      ((slope f hf (0,1)).smul ((hreg.fderiv_right (m := ∞) (by simp)).add
        (contDiffAt_const.smul (pn.fderiv_right (m := ∞) (by simp)))))
  have alpha : ContDiffAt ℝ ∞ (tokamakEliminationAlpha B H P) x := (slope P sp (0,1)).div dreg hd
  have m : ContDiffAt ℝ ∞ (tokamakEliminationM B p H P) x := (dreg.inv hd).smul (cov P sp)
  exact ⟨alpha,(slope L sl (0,1)).sub (mult.mul alpha),m,(cov L sl).sub (mult.smul m)⟩

/-- Original E/F/Q data produce one set of smooth coefficients near the entire axis,
valid simultaneously for every Euclidean rotation. Alpha vanishes on the axis. -/
theorem strongQS_axis_smooth_elimination {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ (H r : ℝ) (P L : Plane → ℝ), 0 < H ∧ 0 < r ∧ fderiv ℝ P 0 = 0 ∧
      (∀ w ∈ ball (0:Plane) r, ContDiffAt ℝ ∞ P w ∧ ContDiffAt ℝ ∞ L w ∧
        0 < tokamakProfileDenominator P H w) ∧
      ∀ x ∈ closure Ω, grad ψ x = 0 →
        tokamakMagneticObservations B H x = 0 ∧ tokamakEliminationAlpha B H P x = 0 ∧
        ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ 0 < tokamakPhysicalDenominator B H P y ∧
          p y = P (tokamakMagneticObservations B H y) ∧ currentRatio B y = L (tokamakMagneticObservations B H y) ∧
          ContDiffAt ℝ ∞ (tokamakEliminationAlpha B H P) y ∧ ContDiffAt ℝ ∞ (tokamakEliminationEta B H P L) y ∧
          ContDiffAt ℝ ∞ (tokamakEliminationM B p H P) y ∧ ContDiffAt ℝ ∞ (tokamakEliminationN B p H P L) y ∧
          ∀ a o : V, let X := K a o
                     let U := corrected X B p
                     let s := scalarVariation X B p
                     act X p y = tokamakEliminationAlpha B H P y * act B s y + tokamakEliminationM B p H P y (U y) ∧
                     act X (currentRatio B) y = tokamakEliminationEta B H P L y * act B s y +
                       tokamakEliminationN B p H P L y (U y) := by
  obtain ⟨H,r,P,L,hH,hr,dp,reg,axis⟩ := strongQS_axis_smooth_profiles ho he hq
  refine ⟨H,r,P,L,hH,hr,dp,reg,?_⟩
  intro x hx critical
  obtain ⟨n₀,germ⟩ := axis x hx critical
  have profile : p =ᶠ[𝓝 x] P ∘ tokamakMagneticObservations B H := germ.mono fun _ h => h.2.2.1
  have ratio : currentRatio B =ᶠ[𝓝 x] L ∘ tokamakMagneticObservations B H := germ.mono fun _ h => h.2.2.2
  refine ⟨n₀,by simp [tokamakEliminationAlpha,tokamakProfileSlope,n₀,dp],?_⟩
  filter_upwards [germ,profile.eventuallyEq_nhds,ratio.eventuallyEq_nhds] with y hy pf lf
  obtain ⟨inside,wy,peq,leq⟩ := hy
  obtain ⟨sp,sl,positive⟩ := reg _ wy
  rw [← tokamak_physical_denominator_eq] at positive
  obtain ⟨ca,ce,cm,cn⟩ := tokamak_elimination_coefficients_smooth he (subset_closure inside) sp sl positive.ne'
  exact ⟨inside,positive,peq,leq,ca,ce,cm,cn,tokamak_smooth_elimination_at ho he inside sp sl positive pf lf⟩

#print axioms tokamak_physical_denominator_eq
#print axioms tokamak_smooth_elimination_at
#print axioms tokamak_elimination_coefficients_smooth
#print axioms strongQS_axis_smooth_elimination
end QSR.Target
