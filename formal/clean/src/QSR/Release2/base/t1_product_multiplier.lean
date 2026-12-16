import QSR.Release2.base.t1_shifted_spatial
import QSR.Release2.base.t1_radial_hessian

/-! Cartesian derivatives of the multiplier which separates the shifted
physical phase from an ordinary integer phase. -/
noncomputable section
namespace T1PhysicalMode
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakHessianEnergy QSR.TokamakScalarCommutator
open Filter Set Matrix
open scoped Topology ContDiff
open private length_d length_cont from QSR.TokamakRadialPhase
open private coord_le from QSR.Release2.base.t1_radial_hessian
open private r_smooth from QSR.Release2.base.t1_shifted_spatial

def bRad (A r : ℝ) := Real.sqrt (1+A*r)
def bSpace (A : ℝ) (o x : V) := bRad A (rdist o x)
private def b1 (A r : ℝ) := A/(2*bRad A r)
private def b2 (A r : ℝ) := -A^2/(4*bRad A r^3)

theorem b_smooth {o x : V} {A : ℝ} (amp : 0≤A) (hr : 0 < rdist o x) :
    ContDiffAt ℝ ∞ (bSpace A o) x := by
  exact (contDiffAt_const.add (contDiffAt_const.mul (r_smooth hr))).sqrt (by positivity : 1+A*rdist o x≠0)

private theorem scalar_derivs {A r : ℝ} (top : 0<1+A*r) :
    HasDerivAt (bRad A) (b1 A r) r ∧ HasDerivAt (b1 A) (b2 A r) r := by
  have bp : 0 < bRad A r := Real.sqrt_pos.mpr top
  have d0 := ((hasDerivAt_id r).const_mul A).const_add 1
  have d1 : HasDerivAt (bRad A) (b1 A r) r := by
    convert d0.sqrt top.ne' using 1
    dsimp [b1,bRad]
    ring
  refine ⟨d1,?_⟩
  convert (hasDerivAt_const r A).div (d1.const_mul 2) (by positivity : 2*bRad A r≠0) using 1
  unfold b1 b2
  field_simp [bp.ne']
  ring

private theorem coord1 {A : ℝ} {o x : V} (amp : 0≤A) (hr : 0<rdist o x) (j : Fin 3) :
    cartesianPartial j (bSpace A o) x = b1 A (rdist o x)*((x-o) j/rdist o x) := by
  have d := (scalar_derivs (by positivity : 0<1+A*rdist o x)).1.comp_hasFDerivAt x (length_d o x hr)
  change fderiv ℝ (bRad A ∘ rdist o) x (basisVec j) = _
  rw [d.fderiv]
  change b1 A _ * ((rdist o x)⁻¹*((x-o) ⬝ᵥ basisVec j)) = _
  simp only [basisVec,dotProduct_single,mul_one]
  ring

private theorem coord2 {A : ℝ} {o x : V} (amp : 0≤A) (hr : 0<rdist o x) (i j : Fin 3) :
    let r := rdist o x
    let n := fun (j : Fin 3) => (x-o) j/r
    second i j (bSpace A o) x = b2 A r*n i*n j + b1 A r/r*((basisVec i) j-n i*n j) := by
  intro r n
  have eq : cartesianPartial j (bSpace A o) =ᶠ[𝓝 x] fun y => b1 A (rdist o y)*((y-o) j/rdist o y) := by
    filter_upwards [(length_cont o).continuousAt.eventually (Ioi_mem_nhds hr)] with y hy using coord1 amp hy j
  have dR := length_d o x hr
  have dN := ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const o)).mul ((hasDerivAt_inv hr.ne').comp_hasFDerivAt x dR)
  have der := ((scalar_derivs (by positivity : 0<1+A*rdist o x)).2.comp_hasFDerivAt x dR).mul dN
  change fderiv ℝ (cartesianPartial j (bSpace A o)) x (basisVec i) = _
  rw [eq.fderiv_eq (𝕜:=ℝ)]
  apply Eq.trans (DFunLike.congr_fun der.fderiv (basisVec i))
  change b1 A r*((x-o) j * (-(r^2)⁻¹*(r⁻¹*((x-o) ⬝ᵥ basisVec i))) + r⁻¹*(basisVec i) j) +
    ((x-o) j*r⁻¹)*(b2 A r*(r⁻¹*((x-o) ⬝ᵥ basisVec i))) = _
  simp only [basisVec,dotProduct_single,mul_one]
  dsimp only [n]
  field_simp [show r≠0 from hr.ne']; ring

theorem multiplier_derivative_bounds {A : ℝ} {o x : V} (amp : 0≤A) (hr : 0<rdist o x) (i j : Fin 3) :
    let r := rdist o x
    let b := bSpace A o x
    |cartesianPartial i (bSpace A o) x| ≤ b/r ∧ |second i j (bSpace A o) x| ≤ 3*b/r^2 := by
  intro r b
  let n := fun (j : Fin 3) => (x-o) j/r
  have pos : 0<1+A*r := by change 0<r at hr; positivity
  have bp : 0<b := Real.sqrt_pos.mpr pos
  have bs : b^2 = 1+A*r := Real.sq_sqrt pos.le
  have bn : 0≤b1 A r := div_nonneg amp (by change 0 ≤ 2*b; positivity)
  have first : b1 A r ≤ b/r := by
    change A/(2*b) ≤ _
    apply (div_le_div_iff₀ (by positivity) hr).mpr
    nlinarith only [bs,pos]
  have xy : (A*r)^2 ≤ b^4 := by
    have small : A*r ≤ b^2 := by linarith
    exact (pow_le_pow_left₀ (mul_nonneg amp hr.le) small 2).trans_eq (by ring)
  have two : |b2 A r| ≤ b/r^2 := by
    change |-(A^2)/(4*b^3)| ≤ _
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by positivity)]
    apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hr)).mpr
    nlinarith only [xy,pow_nonneg bp.le 4]
  have unit (j : Fin 3) : |n j|≤1 := by
    rw [show n j=(x-o) j/r from rfl,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact coord_le _ _
  have kk : |(basisVec i) j|≤1 := by
    simp [basisVec,Pi.single_apply]; split <;> norm_num
  have pair : |n i*n j|≤1 := (abs_mul ..).le.trans ((mul_le_mul (unit i) (unit j) (abs_nonneg _) zero_le_one).trans_eq (by ring))
  have top : |(basisVec i) j-n i*n j|≤2 := (abs_sub ..).trans (by linarith [kk,pair])
  constructor
  · rw [coord1 amp hr i,abs_mul,abs_of_nonneg bn]
    exact (mul_le_mul_of_nonneg_left (unit i) bn).trans (by simpa using first)
  · rw [coord2 amp hr i j]
    change |b2 A r*n i*n j+b1 A r/r*((basisVec i) j-n i*n j)| ≤ _
    apply (abs_add_le ..).trans
    rw [mul_assoc,abs_mul (b2 A r) _,abs_mul (b1 A r/r) _,abs_div,abs_of_nonneg bn,abs_of_pos hr]
    have l := mul_le_mul two pair (abs_nonneg _) (div_nonneg bp.le (sq_nonneg _))
    have rr := mul_le_mul (div_le_div_of_nonneg_right first hr.le) top (abs_nonneg _) (by positivity : 0≤b/r/r)
    calc
      _ ≤ b/r^2*1+(b/r/r)*2 := add_le_add l rr
      _ = _ := by ring

#print axioms b_smooth
#print axioms multiplier_derivative_bounds
end T1PhysicalMode
