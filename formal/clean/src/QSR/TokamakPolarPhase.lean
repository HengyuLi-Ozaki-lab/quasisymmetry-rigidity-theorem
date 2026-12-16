import QSR.TokamakOrbitLabels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! The angular phase of the actual averaged section in its canonical physical frame. -/
noncomputable section
namespace QSR.Target
open QSR.LocalJet QSR.TokamakTaylor QSR.CircleElimination QSR.Rotation Set Filter Function Matrix
open scoped Topology ContDiff

/-- An oriented Euclidean frame specified by its unit radial and axial directions. -/
structure TokamakPolarFrame where
  e1 : V
  n : V
  unit1 : e1 ⬝ᵥ e1 = 1
  unitN : n ⬝ᵥ n = 1
  orth : n ⬝ᵥ e1 = 0

namespace TokamakPolarFrame

def e2 (f : TokamakPolarFrame) : V := f.n ×₃ f.e1

def radial (f : TokamakPolarFrame) (φ : ℝ) : V := Real.cos φ • f.e1 + Real.sin φ • f.e2

def azimuthal (f : TokamakPolarFrame) (φ : ℝ) : V := (-Real.sin φ) • f.e1 + Real.cos φ • f.e2

def cylinder (f : TokamakPolarFrame) (o : V) (R : ℝ) (q : Cyl) : V :=
  o + (R+q.2.1) • f.radial q.1 + q.2.2 • f.n

def phase (f : TokamakPolarFrame) (m : Plane → V) (w : Plane) : ℝ :=
  Real.arctan ((f.e2 ⬝ᵥ m w) / (f.e1 ⬝ᵥ m w))

@[simp] theorem unit2 (f : TokamakPolarFrame) : f.e2 ⬝ᵥ f.e2 = 1 := by
  simp [e2,cross_dot_cross,f.unit1,f.unitN,f.orth]

private theorem vector_triple (a b c : V) : a ×₃ (b ×₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  funext i
  fin_cases i <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring

theorem oriented (f : TokamakPolarFrame) : f.e1 ×₃ f.e2 = f.n ∧ f.n ×₃ f.e2 = -f.e1 := by
  simp [e2,vector_triple,f.orth,dotProduct_comm f.e1 f.n,f.unit1,f.unitN]

theorem components (f : TokamakPolarFrame) (v : V) :
    (f.e1 ⬝ᵥ v) • f.e1 + (f.e2 ⬝ᵥ v) • f.e2 + (f.n ⬝ᵥ v) • f.n = v := by
  have ne : f.e2 ⬝ᵥ (f.n ×₃ f.e1) ≠ 0 := (show f.e2 ⬝ᵥ f.e2 ≠ 0 by rw [f.unit2]; norm_num)
  have z₁ : f.e1 ⬝ᵥ f.e2 = 0 := dot_cross_self _ _
  have z₂ : f.n ⬝ᵥ f.e2 = 0 := dot_self_cross _ _
  apply sub_eq_zero.mp
  apply QSR.VacuumRank.separates ne <;>
    simp [dotProduct_sub,dotProduct_add,dotProduct_smul,f.unit1,f.unitN,f.orth,z₁,z₂,
      dotProduct_comm f.e2 f.e1,dotProduct_comm f.e2 f.n,dotProduct_comm f.e1 f.n]

theorem length_sq (f : TokamakPolarFrame) (v : V) :
    v ⬝ᵥ v = (f.e1 ⬝ᵥ v)^2 + (f.e2 ⬝ᵥ v)^2 + (f.n ⬝ᵥ v)^2 := by
  have h := congrArg (fun y : V => y ⬝ᵥ v) (f.components v)
  simpa [add_dotProduct,smul_dotProduct,pow_two] using h.symm

theorem radial_deriv (f : TokamakPolarFrame) (φ : ℝ) :
    HasDerivAt f.radial (f.azimuthal φ) φ :=
  ((Real.hasDerivAt_cos φ).smul_const f.e1).add ((Real.hasDerivAt_sin φ).smul_const f.e2)

theorem azimuthal_deriv (f : TokamakPolarFrame) (φ : ℝ) :
    HasDerivAt f.azimuthal (-f.radial φ) φ := by
  change HasDerivAt (fun s => (-Real.sin s) • f.e1 + Real.cos s • f.e2) _ _
  simpa [radial,neg_add_rev,add_comm] using
    (((Real.hasDerivAt_sin φ).neg.smul_const f.e1).add ((Real.hasDerivAt_cos φ).smul_const f.e2))

theorem axial_cross_radial (f : TokamakPolarFrame) (φ : ℝ) :
    f.n ×₃ f.radial φ = f.azimuthal φ := by
  rw [radial,map_add,map_smul,map_smul]
  change Real.cos φ • f.e2 + Real.sin φ • (f.n ×₃ f.e2) = _
  rw [f.oriented.2]
  simp [azimuthal,add_comm]

/-- The full orthonormal positively oriented frame at arbitrary physical phase. -/
def rotated (f : TokamakPolarFrame) (φ : ℝ) : TokamakPolarFrame where
  e1 := f.radial φ
  n := f.n
  unit1 := by
    have l : f.e1 ⬝ᵥ f.e2 = 0 := dot_cross_self ..
    have r := (dotProduct_comm f.e2 f.e1).trans l
    simp only [radial,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,f.unit1,f.unit2,l,r,mul_zero,mul_one,zero_add,add_zero]
    nlinarith only [Real.sin_sq_add_cos_sq φ]
  unitN := f.unitN
  orth := by
    have r : f.n ⬝ᵥ f.e2 = 0 := dot_self_cross ..
    simp [radial,dotProduct_add,dotProduct_smul,f.orth,r]

theorem rotated_e2 (f : TokamakPolarFrame) (φ : ℝ) : (f.rotated φ).e2 = f.azimuthal φ :=
  f.axial_cross_radial φ

theorem frame_vectors (f : TokamakPolarFrame) (φ : ℝ) :
    f.radial φ ⬝ᵥ f.radial φ = 1 ∧ f.azimuthal φ ⬝ᵥ f.azimuthal φ = 1 ∧
    f.n ⬝ᵥ f.radial φ = 0 ∧ f.n ⬝ᵥ f.azimuthal φ = 0 ∧
    f.radial φ ⬝ᵥ f.azimuthal φ = 0 ∧ f.radial φ ×₃ f.azimuthal φ = f.n := by
  rw [← f.rotated_e2 φ]
  let g := f.rotated φ
  exact ⟨g.unit1,g.unit2,g.orth,dot_self_cross ..,dot_cross_self ..,g.oriented.1⟩

theorem turn_radial (f : TokamakPolarFrame) {b : V} {d : ℝ} (angular : b = d • f.n) (t φ : ℝ) :
    tokamakTurn b t (f.radial φ) = f.radial (d*t+φ) := by
  let P := fun s : ℝ => f.radial (d*s+φ)
  have path (s : ℝ) : HasDerivAt P (b ×₃ P s) s := by
    have arg : HasDerivAt (fun u : ℝ => d*u+φ) d s := by
      simpa using ((hasDerivAt_id s).const_mul d).add_const φ
    have e := (f.radial_deriv (d*s+φ)).scomp s arg
    simpa only [P,angular,LinearMap.map_smul₂,f.axial_cross_radial] using e
  have loc := tokamakTurn_of_trajectory (P := P) convex_univ (mem_univ 0) (fun s _ => path s) (mem_univ t)
  simpa [P] using loc.symm

end TokamakPolarFrame

def tokamakAngularSpeed (b : V) : ℝ := Real.sqrt (b ⬝ᵥ b)

theorem tokamak_angular_speed_pos {b : V} (bn : b ≠ 0) : 0 < tokamakAngularSpeed b :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (b i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr bn)))

/-- The canonical frame points radially through the marked section and axially along the
actual angular velocity. Its azimuthal direction is fixed by the Cartesian orientation. -/
def tokamakPolarFrame {b x : V} {R₂ : ℝ} (bn : b ≠ 0) (rp : 0 < R₂)
    (perp : b ⬝ᵥ x = 0) (rad : x ⬝ᵥ x = R₂) : TokamakPolarFrame where
  e1 := (Real.sqrt R₂)⁻¹ • x
  n := (tokamakAngularSpeed b)⁻¹ • b
  unit1 := by
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,rad]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr rp)]
  unitN := by
    have h := tokamak_angular_speed_pos bn
    have s : (tokamakAngularSpeed b)^2 = b ⬝ᵥ b :=
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (b i))
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
    field_simp [h.ne']
    nlinarith
  orth := by simp [smul_dotProduct,dotProduct_smul,perp]

private theorem polar_positive_half {X Y : ℝ} (hx : 0 < X) :
    let ρ := Real.sqrt (X^2+Y^2)
    let δ := Real.arctan (Y/X)
    ρ * Real.cos δ = X ∧ ρ * Real.sin δ = Y := by
  intro ρ δ
  have pos : 0 < X^2 + Y^2 := by positivity
  have sq : 1+(Y/X)^2 = (X^2+Y^2)/X^2 := by field_simp
  have s : Real.sqrt (1+(Y/X)^2) = ρ/X := by
    rw [sq,Real.sqrt_div pos.le,Real.sqrt_sq hx.le]
  dsimp [δ]
  rw [Real.cos_arctan,Real.sin_arctan,s]
  have nz : ρ ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  constructor <;> field_simp

/-- Local section phase in physical radius and height. One neighbourhood of the transverse
origin works simultaneously for every real time. -/
theorem tokamak_polar_phase {m : Plane → V} {b o : V} {R₂ : ℝ} (bn : b ≠ 0) (rp : 0 < R₂)
    (perp : b ⬝ᵥ m 0 = 0) (rad : m 0 ⬝ᵥ m 0 = R₂) (ms : ContDiffAt ℝ ∞ m 0) :
    let f := tokamakPolarFrame bn rp perp rad
    let d := tokamakAngularSpeed b
    let R := Real.sqrt R₂
    let P := fun w : Plane => tokamakPhysicalNormal b o R₂ (o+m w)
    b = d • f.n ∧ m 0 = R • f.e1 ∧ f.phase m 0 = 0 ∧ ContDiffAt ℝ ∞ (f.phase m) 0 ∧
      ∀ᶠ w in 𝓝 0, 0 < R+(P w).1 ∧ ∀ t : ℝ,
        f.cylinder o R (d*t+f.phase m w,P w) = o+tokamakTurn b t (m w) := by
  intro f d R P
  have dn : d ≠ 0 := (tokamak_angular_speed_pos bn).ne'
  have rn : R ≠ 0 := (Real.sqrt_pos.mpr rp).ne'
  have b₀ : b = d • f.n := by change b = d • (d⁻¹ • b); rw [smul_smul,mul_inv_cancel₀ dn,one_smul]
  have x₀ : m 0 = R • f.e1 := by change m 0 = R • (R⁻¹ • m 0); rw [smul_smul,mul_inv_cancel₀ rn,one_smul]
  let X := fun w => f.e1 ⬝ᵥ m w
  let Y := fun w => f.e2 ⬝ᵥ m w
  let Z := fun w => f.n ⬝ᵥ m w
  have sx : ContDiffAt ℝ ∞ X 0 := (dotCLM f.e1).contDiff.contDiffAt.comp 0 ms
  have sy : ContDiffAt ℝ ∞ Y 0 := (dotCLM f.e2).contDiff.contDiffAt.comp 0 ms
  have x0 : X 0 = R := by simp [X,x₀,dotProduct_smul,f.unit1]
  have y0 : Y 0 = 0 := by
    have zero : f.e2 ⬝ᵥ f.e1 = 0 := (dotProduct_comm ..).trans (dot_cross_self ..)
    simp [Y,x₀,dotProduct_smul,zero]
  have xPos : 0 < X 0 := x0 ▸ Real.sqrt_pos.mpr rp
  have dh : ContDiffAt ℝ ∞ (f.phase m) 0 :=
    Real.contDiff_arctan.contDiffAt.comp 0 (sy.div sx xPos.ne')
  refine ⟨b₀,x₀,?_,dh,?_⟩
  · change Real.arctan (Y 0 / X 0) = 0
    rw [y0,zero_div,Real.arctan_zero]
  filter_upwards [sx.continuousAt (Ioi_mem_nhds xPos)] with w hw
  have hp : 0 < X w ^ 2 + Y w ^ 2 := by have : 0 < X w := hw; positivity
  let ρ := Real.sqrt (X w ^ 2 + Y w ^ 2)
  have polar := polar_positive_half (Y := Y w) (show 0 < X w from hw)
  have coord : P w = (ρ-R,Z w) := by
    change tokamakPhysicalNormal b o R₂ (o + m w) = _
    rw [tokamak_physical_normal_formula b o rp.le,add_sub_cancel_left]
    have vert : (b ⬝ᵥ m w) / Real.sqrt (b ⬝ᵥ b) = Z w := by
      change (b ⬝ᵥ m w) / d = Z w
      calc
        _ = (d * Z w) / d := by congr 1; exact congrArg (fun c : V => c ⬝ᵥ m w) b₀ |>.trans (smul_dotProduct ..)
        _ = Z w := by field_simp
    rw [vert,f.length_sq (m w)]
    dsimp [ρ,R,Z,X,Y]
    ring_nf
  have pos : 0 < R + (P w).1 := by rw [coord]; simpa [ρ] using Real.sqrt_pos.mpr hp
  refine ⟨pos,?_⟩
  have rep : ρ • f.radial (f.phase m w) + Z w • f.n = m w := by
    rw [TokamakPolarFrame.radial,smul_add,smul_smul,smul_smul]
    change (ρ * Real.cos (Real.arctan (Y w/X w))) • f.e1 +
      (ρ * Real.sin (Real.arctan (Y w/X w))) • f.e2 + Z w • f.n = _
    rw [polar.1,polar.2]
    exact f.components (m w)
  intro t
  have fixed : tokamakTurn b t f.n = f.n :=
    (tokamakTurn_rigid b t).2.2 _ (by rw [b₀,LinearMap.map_smul₂,cross_self,smul_zero])
  rw [TokamakPolarFrame.cylinder,coord]
  change o + (R+(ρ-R)) • f.radial (d*t+f.phase m w) + Z w • f.n = o + tokamakTurn b t (m w)
  rw [show R+(ρ-R) = ρ by ring,← f.turn_radial b₀ t,← rep,map_add,map_smul,map_smul,fixed,add_assoc]

/-- The actual period average has the same physical polar coordinates, with its phase
constructed directly from its section. Only smoothness and circle geometry at the mark
are used; the equality holds for all times on a common disk germ. -/
theorem tokamak_actual_average_polar_phase {b o : V} {R₂ T : ℝ} {F : Cyl → V}
    (bn : b ≠ 0) (rp : 0 < R₂) :
    let U := tokamakTurnEquiv b
    let A := tokamakFlowAverage T U o F
    let m := tokamakFlowMean T U o F
    let P := fun w : Plane => tokamakPhysicalNormal b o R₂ (A (0,w))
    let d := tokamakAngularSpeed b
    let R := Real.sqrt R₂
    ContDiffAt ℝ ∞ A (0,0) → b ⬝ᵥ (A (0,0)-o) = 0 →
    (A (0,0)-o) ⬝ᵥ (A (0,0)-o) = R₂ →
    ∃ f : TokamakPolarFrame, b = d • f.n ∧ m 0 = R • f.e1 ∧
      f.phase m 0 = 0 ∧ ContDiffAt ℝ ∞ (f.phase m) 0 ∧
      ∀ᶠ w in 𝓝 0, 0 < R+(P w).1 ∧ ∀ t : ℝ,
        f.cylinder o R (d*t+f.phase m w,P w) = A (t,w) := by
  intro U A m P d R sa perp rad
  have mark (w : Plane) : A (0,w) = o + m w := by
    change o + tokamakTurn b 0 (m w) = o + m w
    rw [tokamakTurn_zero]
    rfl
  have centred : (fun w : Plane => A (0,w)-o) = m := by
    funext w
    rw [mark,add_sub_cancel_left]
  have sm : ContDiffAt ℝ ∞ m 0 := by
    rw [← centred]
    exact (sa.comp (0:Plane) (contDiffAt_const.prodMk contDiffAt_id)).sub contDiffAt_const
  rw [mark,add_sub_cancel_left] at perp rad
  let f := tokamakPolarFrame bn rp perp rad
  obtain ⟨hb,hx,hp,hs,germ⟩ := tokamak_polar_phase (o := o) bn rp perp rad sm
  refine ⟨f,hb,hx,hp,hs,?_⟩
  filter_upwards [germ] with w hw
  change 0 < R+(tokamakPhysicalNormal b o R₂ (A (0,w))).1 ∧ ∀ t : ℝ,
    f.cylinder o R (d*t+f.phase m w,tokamakPhysicalNormal b o R₂ (A (0,w))) = A (t,w)
  rw [mark]
  exact hw

#print axioms tokamak_actual_average_polar_phase
#print axioms TokamakPolarFrame.frame_vectors
#print axioms TokamakPolarFrame.oriented
#print axioms TokamakPolarFrame.radial_deriv
#print axioms TokamakPolarFrame.azimuthal_deriv
#print axioms TokamakPolarFrame.turn_radial
#print axioms tokamak_polar_phase
end QSR.Target
