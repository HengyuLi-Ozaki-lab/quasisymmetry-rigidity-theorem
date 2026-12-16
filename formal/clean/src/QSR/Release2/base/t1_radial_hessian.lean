import QSR.Release2.base.t1_flat_gradient
import QSR.TokamakHighCurvature

/-! Derivatives of the actual radial Hessian multiplier, with recovery of all
physical Cartesian second derivatives. -/
noncomputable section
namespace T1RadialHessian
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakHessianEnergy QSR.TokamakScalarCommutator
open T1FlatGradient MeasureTheory Filter Set Matrix
open scoped Topology ContDiff
open private length_d length_cont from QSR.TokamakRadialPhase
open private abs_dot_bound from QSR.TokamakSmoothSymbol
open private len_sq len_nonneg from QSR.TokamakRellichPerturbation

def profile (L k r : ℝ) := Real.sqrt (1+k*r)/(L-k*r)
def radialKappa (L k : ℝ) (o x : V) := profile L k (cartLength (x-o))
private def a (k r : ℝ) := k/(2*(1+k*r))
private def b (L k r : ℝ) := k/(L-k*r)
private def dr1 (L k r : ℝ) := profile L k r * (a k r+b L k r)
private def dr2 (L k r : ℝ) := profile L k r * ((a k r+b L k r)^2-2*a k r^2+b L k r^2)

private theorem scalar_derivatives {L k r : ℝ} (top : 0 < 1+k*r) (bottom : 0 < L-k*r) :
    HasDerivAt (profile L k) (dr1 L k r) r ∧ HasDerivAt (dr1 L k) (dr2 L k r) r := by
  have hh : HasDerivAt (fun t : ℝ => 1+k*t) k r := by simpa using (((hasDerivAt_id r).const_mul k).const_add 1)
  have hs : HasDerivAt (fun t : ℝ => L-k*t) (-k) r := by simpa using (hasDerivAt_const r L).sub ((hasDerivAt_id r).const_mul k)
  have ss := Real.sq_sqrt top.le
  have root := Real.sqrt_pos.mpr top
  have first : HasDerivAt (profile L k) (dr1 L k r) r := by
    convert (hh.sqrt top.ne').div hs bottom.ne' using 1
    dsimp [dr1,profile,a,b]
    field_simp [top.ne',bottom.ne',root.ne']
    linear_combination (2*k*(L-k*r)^3) * ss
  have da : HasDerivAt (a k) (-2*a k r^2) r := by
    convert (hasDerivAt_const r k).div (hh.const_mul 2) (mul_ne_zero (by norm_num) top.ne') using 1
    dsimp [a]
    field_simp [top.ne']; ring
  have db : HasDerivAt (b L k) (b L k r^2) r := by
    convert (hasDerivAt_const r k).div hs bottom.ne' using 1
    dsimp [b]
    field_simp [bottom.ne']; ring
  refine ⟨first,?_⟩
  convert first.mul (da.add db) using 1
  dsimp only [dr1,dr2]
  ring

private theorem scalar_bounds {L k r : ℝ} (positive : 0 < r) (hh : 0 ≤ k*r)
    (hs : 1 ≤ L-k*r) (cap : k*r ≤ L-k*r) :
    |dr1 L k r| ≤ 2*profile L k r/r ∧ |dr2 L k r| ≤ 8*profile L k r/r^2 := by
  have top : 0 < 1+k*r := by linarith
  have bottom : 0 < L-k*r := by linarith
  have kp : 0 ≤ k := nonneg_of_mul_nonneg_left hh positive
  have ap : 0 ≤ a k r := div_nonneg kp (by positivity)
  have bp : 0 ≤ b L k r := div_nonneg kp bottom.le
  have Kp : 0 ≤ profile L k r := div_nonneg (Real.sqrt_nonneg _) bottom.le
  have ar : a k r*r ≤ 1 := by
    rw [a,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*(1+k*r))]
    linarith
  have br : b L k r*r ≤ 1 := by
    rw [b,div_mul_eq_mul_div,div_le_iff₀ bottom,one_mul]
    exact cap
  have ar0 := mul_nonneg ap positive.le
  have br0 := mul_nonneg bp positive.le
  have ar2 : (a k r*r)^2 ≤ 1 := by simpa using pow_le_pow_left₀ ar0 ar 2
  have br2 : (b L k r*r)^2 ≤ 1 := by simpa using pow_le_pow_left₀ br0 br 2
  have joint : (a k r+b L k r)*r ≤ 2 := by linarith only [ar,br]
  have joint2 := pow_le_pow_left₀ (mul_nonneg (add_nonneg ap bp) positive.le) joint 2
  constructor
  · rw [dr1,abs_of_nonneg (mul_nonneg Kp (add_nonneg ap bp)),le_div_iff₀ positive]
    nlinarith only [mul_le_mul_of_nonneg_left joint Kp]
  · rw [dr2,abs_mul,abs_of_nonneg Kp,le_div_iff₀ (sq_pos_of_pos positive)]
    have bound : |(a k r+b L k r)^2-2*a k r^2+b L k r^2| * r^2 ≤ 8 := by
      rw [← abs_of_nonneg (sq_nonneg r),← abs_mul,abs_le]
      constructor <;> nlinarith only [joint2,ar2,br2,sq_nonneg ((a k r+b L k r)*r),sq_nonneg (a k r*r),sq_nonneg (b L k r*r)]
    nlinarith only [mul_le_mul_of_nonneg_left bound Kp]

private theorem radius_smooth (o x : V) (hr : 0 < cartLength (x-o)) :
    ContDiffAt ℝ ∞ (fun y => cartLength (y-o)) x := by
  have zz : ContDiffAt ℝ ∞ (fun y : V => y-o) x := contDiffAt_id.sub contDiffAt_const
  have eq := (dotCLM.contDiff.contDiffAt.comp x zz).clm_apply zz
  have pos : 0 < (x-o) ⬝ᵥ (x-o) := by rw [← len_sq]; exact sq_pos_of_pos hr
  exact eq.sqrt pos.ne'

theorem radial_kappa_smooth {L k : ℝ} {o x : V} (hr : 0 < cartLength (x-o))
    (top : 0 < 1+k*cartLength (x-o)) (bottom : 0 < L-k*cartLength (x-o)) :
    ContDiffAt ℝ ∞ (radialKappa L k o) x := by
  have kr := contDiffAt_const (c:=k) |>.mul (radius_smooth o x hr)
  exact ((contDiffAt_const.add kr).sqrt top.ne').div (contDiffAt_const.sub kr) bottom.ne'

private theorem coord_first {L k : ℝ} {o x : V} (hr : 0 < cartLength (x-o))
    (top : 0 < 1+k*cartLength (x-o)) (bottom : 0 < L-k*cartLength (x-o)) (j : Fin 3) :
    let r := cartLength (x-o)
    cartesianPartial j (radialKappa L k o) x = dr1 L k r * ((x-o) j / r) := by
  intro r
  have d := (scalar_derivatives top bottom).1.comp_hasFDerivAt x (length_d o x hr)
  change fderiv ℝ (profile L k ∘ (fun y => cartLength (y-o))) x (basisVec j) = _
  rw [d.fderiv]
  change dr1 L k r * (r⁻¹ * ((x-o) ⬝ᵥ basisVec j)) = _
  simp only [basisVec,dotProduct_single,mul_one]
  ring

private theorem coord_second {L k : ℝ} {o x : V} (hr : 0 < cartLength (x-o))
    (top : 0 < 1+k*cartLength (x-o)) (bottom : 0 < L-k*cartLength (x-o)) (i j : Fin 3) :
    let r := cartLength (x-o)
    let n := fun m => (x-o) m / r
    second i j (radialKappa L k o) x = dr2 L k r*n i*n j +
      dr1 L k r/r*((basisVec i) j - n i*n j) := by
  intro r n
  let radius := fun y : V => cartLength (y-o)
  have cr := (length_cont o).continuousAt (x := x)
  have kn : ContinuousAt (fun y : V => k*radius y) x := continuousAt_const.mul cr
  have eq : cartesianPartial j (radialKappa L k o) =ᶠ[𝓝 x] fun y => dr1 L k (radius y)*((y-o) j/radius y) := by
    filter_upwards [cr.eventually (Ioi_mem_nhds hr),(continuousAt_const.add kn).eventually (Ioi_mem_nhds top),
      (continuousAt_const.sub kn).eventually (Ioi_mem_nhds bottom)] with y pos t s
    exact coord_first pos t s j
  have dR := length_d o x hr
  have dN := ((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const o)).mul ((hasDerivAt_inv hr.ne').comp_hasFDerivAt x dR)
  have der := ((scalar_derivatives top bottom).2.comp_hasFDerivAt x dR).mul dN
  change fderiv ℝ (cartesianPartial j (radialKappa L k o)) x (basisVec i) = _
  rw [eq.fderiv_eq (𝕜:=ℝ)]
  have derivEq := DFunLike.congr_fun der.fderiv (basisVec i)
  change fderiv ℝ (fun y => dr1 L k (radius y) * ((y-o) j/radius y)) x (basisVec i) = _
  apply Eq.trans derivEq
  change dr1 L k r*((x-o) j * (-(r^2)⁻¹ * (r⁻¹*((x-o) ⬝ᵥ basisVec i))) + r⁻¹ * (basisVec i) j) +
    ((x-o) j*r⁻¹)*(dr2 L k r*(r⁻¹*((x-o) ⬝ᵥ basisVec i))) = _
  simp only [basisVec,dotProduct_single,mul_one]
  dsimp only [n]
  field_simp [show r ≠ 0 from hr.ne']; ring

private theorem coord_le (v : V) (i : Fin 3) : |v i| ≤ cartLength v := by
  simpa [cartLength,basisVec,single_dotProduct] using abs_dot_bound (basisVec i) v

/-- Every genuine Cartesian first and second derivative of the weight is
bounded, including all angular and mixed directions. -/
theorem radial_kappa_derivative_bounds {L k : ℝ} {o x : V} (hr : 0 < cartLength (x-o))
    (hh : 0 ≤ k*cartLength (x-o)) (hs : 1 ≤ L-k*cartLength (x-o))
    (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o)) (i j : Fin 3) :
    let r := cartLength (x-o)
    let K := radialKappa L k o x
    |cartesianPartial i (radialKappa L k o) x| ≤ 2*K/r ∧
    |second i j (radialKappa L k o) x| ≤ 12*K/r^2 := by
  intro r K
  let n := fun (i : Fin 3) => (x-o) i/r
  have top : 0 < 1+k*r := by change 0 ≤ k*r at hh; linarith
  have bot : 0 < L-k*r := by change 1 ≤ L-k*r at hs; linarith
  have unit (j : Fin 3) : |n j| ≤ 1 := by
    rw [show n j = (x-o) j/r from rfl,abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]
    exact coord_le _ _
  have kij : |basisVec i j| ≤ 1 := by
    by_cases e : i=j <;> simp [basisVec,Pi.single_apply,e]
  have ul : |n i*n j| ≤ 1 := by rw [abs_mul]; simpa using mul_le_mul (unit i) (unit j) (abs_nonneg _) zero_le_one
  have op : |basisVec i j-n i*n j| ≤ 2 := by linarith only [abs_sub (basisVec i j) (n i*n j),kij,ul]
  obtain ⟨one,two⟩ := scalar_bounds hr hh hs cap
  constructor
  · rw [coord_first hr top bot i,abs_mul]
    exact (mul_le_mul_of_nonneg_left (unit i) (abs_nonneg _)).trans (by simpa using one)
  rw [coord_second hr top bot i j]
  change |dr2 L k r*n i*n j + dr1 L k r/r*(basisVec i j-n i*n j)| ≤ _
  have p1 : |dr2 L k r*n i*n j| ≤ 8*K/r^2 := by
    rw [mul_assoc,abs_mul]
    exact (mul_le_mul_of_nonneg_left ul (abs_nonneg _)).trans (by simpa using two)
  have p2 : |dr1 L k r/r*(basisVec i j-n i*n j)| ≤ 4*K/r^2 := by
    rw [abs_mul,abs_div,abs_of_pos hr]
    have b := mul_le_mul (div_le_div_of_nonneg_right one hr.le) op (abs_nonneg _) (div_nonneg (by
      have : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) bot.le; change 0 ≤ 2*K/r; positivity) hr.le)
    exact b.trans_eq (by change 2*K/r/r*2 = _; ring)
  exact (abs_add_le _ _).trans ((add_le_add p1 p2).trans_eq (by ring))

def gradEnergy (k : ℝ) (o : V) (w : Scalar) (x : V) := radialSum 1 k o x*(grad w x ⬝ᵥ grad w x)
def zeroEnergy (L k : ℝ) (o : V) (w : Scalar) (x : V) :=
  radialSum 1 k o x*(grad (radialPhase L k o) x ⬝ᵥ grad (radialPhase L k o) x)*(w x)^2

private theorem density_scalings {L k : ℝ} {o x : V} (w : Scalar) (hr : 0 < cartLength (x-o))
    (hh : 0 ≤ k*cartLength (x-o)) (hs : 1 ≤ L-k*cartLength (x-o)) (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o)) :
    let r := cartLength (x-o)
    let K := radialKappa L k o x
    let s := L-k*r
    gradEnergy k o w x = s^2*(K/r*cartLength (grad w x))^2 ∧
    zeroEnergy L k o w x = s^4*(K/r^2*|w x|)^2 := by
  intro r K s
  have sp : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have ks : K^2 = (1+k*r)/s^2 := by
    change (Real.sqrt (1+k*r)/s)^2 = _
    rw [div_pow,Real.sq_sqrt (by linarith : 0 ≤ 1+k*cartLength (x-o))]
  have g := (radial_weight_data L k o x hr hh cap).1
  change cartLength (grad (radialPhase L k o) x) = s/r at g
  constructor
  · change (1+k*r)/r^2*(grad w x ⬝ᵥ grad w x) = _
    rw [← len_sq (grad w x),mul_pow,div_pow,ks]
    field_simp [show r ≠ 0 from hr.ne',sp.ne']; ring
  · change (1+k*r)/r^2*(_ ⬝ᵥ _)*(w x)^2 = _
    rw [← len_sq (grad (radialPhase L k o) x),g]
    simp only [mul_pow,div_pow,ks,sq_abs]
    field_simp [show r ≠ 0 from hr.ne',sp.ne']; ring

private theorem corrections {L k : ℝ} {o x : V} (w : Scalar) (hr : 0 < cartLength (x-o))
    (hh : 0 ≤ k*cartLength (x-o)) (hs : 1 ≤ L-k*cartLength (x-o))
    (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o)) (i j : Fin 3) :
    (weightCorrection (radialKappa L k o) w i j x)^2 ≤
      320*(zeroEnergy L k o w x+gradEnergy k o w x) := by
  let r := cartLength (x-o)
  let K := radialKappa L k o
  let s := L-k*r
  let X := cartLength (grad w x)
  let u := K x/r^2*|w x|
  let v := K x/r*X
  have kn : 0 ≤ K x := div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hs)
  have gx (i : Fin 3) : |cartesianPartial i w x| ≤ X := coord_le (grad w x) i
  obtain ⟨ai,ab⟩ := radial_kappa_derivative_bounds hr hh hs cap i j
  have aj := (radial_kappa_derivative_bounds hr hh hs cap j i).1
  have p0 : |second i j K x*w x| ≤ 12*u := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ab (abs_nonneg _)).trans_eq (by dsimp [u]; ring)
  have p1 (t j : Fin 3) : |cartesianPartial t K x * cartesianPartial j w x| ≤ 2*v := by
    rw [abs_mul]
    have m := mul_le_mul (radial_kappa_derivative_bounds hr hh hs cap t j).1 (gx j)
      (abs_nonneg _) (show 0 ≤ 2*K x/r from div_nonneg (by positivity) hr.le)
    exact m.trans_eq (by dsimp [v]; ring)
  have total : |weightCorrection K w i j x| ≤ 12*u+4*v := by
    change |second i j K x*w x + cartesianPartial j K x * cartesianPartial i w x + cartesianPartial i K x * cartesianPartial j w x| ≤ _
    apply (abs_add_le _ _).trans
    apply (add_le_add_right (abs_add_le _ _) _).trans
    linarith only [p0,p1 j i,p1 i j]
  have power := pow_le_pow_left₀ (abs_nonneg _) total 2
  rw [sq_abs] at power
  have s2 : 1 ≤ s^2 := by simpa using pow_le_pow_left₀ zero_le_one hs 2
  have s4 : 1 ≤ s^4 := by simpa using pow_le_pow_left₀ zero_le_one hs 4
  obtain ⟨G,Z⟩ := density_scalings w hr hh hs cap
  change gradEnergy k o w x = s^2*v^2 at G
  change zeroEnergy L k o w x = s^4*u^2 at Z
  have gu := mul_le_mul_of_nonneg_right s4 (sq_nonneg u)
  have gv := mul_le_mul_of_nonneg_right s2 (sq_nonneg v)
  rw [G,Z]
  nlinarith only [power,sq_nonneg (12*u-4*v),gu,gv,sq_nonneg u,sq_nonneg v]

private theorem nine (c : Fin 3 → Fin 3 → ℝ) (B : ℝ) (cb : ∀ i j, c i j ^ 2 ≤ B) :
    (∑ i, c i i)^2 ≤ 9*B ∧ (∑ i, ∑ j, c i j ^ 2) ≤ 9*B := by
  constructor
  · rw [Fin.sum_univ_three]
    nlinarith only [cb 0 0,cb 1 1,cb 2 2,sq_nonneg (c 0 0 - c 1 1),sq_nonneg (c 1 1 - c 2 2),sq_nonneg (c 2 2-c 0 0)]
  · calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, B := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => cb i j
      _ = _ := by simp; ring

open private div_gradient_laplacian from QSR.Release2.base.t1_flat_gradient
open private trace_flat from QSR.TokamakRellichMultiplier

private theorem laplacian_bound {L k : ℝ} {o x : V} {w : Scalar} (sw : ContDiff ℝ ∞ w)
    (hr : 0 < cartLength (x-o)) (hh : 0 ≤ k*cartLength (x-o)) (hs : 1 ≤ L-k*cartLength (x-o))
    (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o)) :
    (radialKappa L k o x * tokamakLaplacian w x)^2 ≤
      6*(flatConjugate (radialPhase L k o) w x)^2 + 12*(zeroEnergy L k o w x+gradEnergy k o w x) := by
  let r := cartLength (x-o)
  let h := k*r
  let s := L-h
  let K := radialKappa L k o x
  let φ := radialPhase L k o
  let F := flatConjugate φ w x
  let X := grad w x
  let g := grad φ x
  let u := K/r^2*|w x|
  let v := K/r*cartLength X
  change 0 ≤ h at hh
  change 1 ≤ s at hs
  change h ≤ s at cap
  have sn : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have kn : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) sn.le
  have q : 0 ≤ s^2+s-h := by linarith only [sq_nonneg s, cap]
  have ss : s ≤ s^2 := by nlinarith only [sq_nonneg (s-1),hs]
  have qp : s^2+s-h ≤ 2*s^2 := by linarith
  have k2 : K^2 ≤ 2 := by
    change (Real.sqrt (1+h)/s)^2 ≤ 2
    rw [div_pow,Real.sq_sqrt (by linarith),div_le_iff₀ (sq_pos_of_pos sn)]
    linarith
  have gl : cartLength g = s/r := (radial_weight_data L k o x hr hh cap).1
  have gg : g ⬝ᵥ g = (s/r)^2 := by rw [← len_sq,gl]
  have dd : div (grad φ) x = (h-s)/r^2 := by
    have tr := trace_flat L k o x hr
    convert tr using 1
    dsimp [s,h,r]; ring
  let B := K*(g ⬝ᵥ X)
  let C := K*((s^2+s-h)/r^2)*w x
  have Lf : K * tokamakLaplacian w x = K*F+2*B-C := by
    dsimp only [F,flatConjugate,B,C]
    change _ = K*(div (grad w) x - 2*(g ⬝ᵥ X) + (g ⬝ᵥ g-div (grad φ) x)*w x) + _ - _
    rw [div_gradient_laplacian sw.contDiffAt,gg,dd]
    ring
  have B1 : |B| ≤ s*v := by
    rw [show B = K*(g ⬝ᵥ X) by rfl,abs_mul,abs_of_nonneg kn]
    have m := mul_le_mul_of_nonneg_left (abs_dot_bound g X) kn
    rw [gl] at m
    exact m.trans_eq (by dsimp [v]; ring)
  have C1 : |C| ≤ 2*s^2*u := by
    simp only [C,abs_mul,abs_of_nonneg kn,abs_div,abs_of_nonneg q,abs_of_nonneg (sq_nonneg r)]
    have v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right qp (sq_nonneg r)) kn) (abs_nonneg (w x))
    exact v.trans_eq (by dsimp [u]; ring)
  have BF : (K*F)^2 ≤ 2*F^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right k2 (sq_nonneg _)
  have B2 := pow_le_pow_left₀ (abs_nonneg _) B1 2
  have C2 := pow_le_pow_left₀ (abs_nonneg _) C1 2
  rw [sq_abs] at B2 C2
  obtain ⟨G,Z⟩ := density_scalings w hr hh hs cap
  change gradEnergy k o w x = s^2*v^2 at G
  change zeroEnergy L k o w x = s^4*u^2 at Z
  change (K*tokamakLaplacian w x)^2 ≤ 6*F^2+12*(zeroEnergy L k o w x+gradEnergy k o w x)
  rw [Lf,Z,G]
  nlinarith only [BF,B2,C2,sq_nonneg (K*F-2*B),sq_nonneg (K*F+C),sq_nonneg (2*B+C)]

open private integrate_near_test div_smooth from QSR.TokamakRellich
open private partial_germ_zero trace_of_smooth from QSR.TokamakHessianEnergy
open private grad_smooth from QSR.Release2.base.t1_flat_gradient

private theorem smooth_d {w : Scalar} {x : V} (h : ContDiffAt ℝ ∞ w x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (cartesianPartial i w) x := (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

private theorem mu_smooth {k : ℝ} {o x : V} (hr : 0 < cartLength (x-o)) :
    ContDiffAt ℝ ∞ (radialSum 1 k o) x := by
  have r := radius_smooth o x hr
  exact (contDiffAt_const.add (contDiffAt_const.mul r)).div (r.pow 2) (pow_ne_zero _ hr.ne')

/-- The actual conjugated Euclidean Laplacian and the zeroth energy control
all nine second derivatives on the same support. Both coefficients are
independent of the marked point, radius and weight parameters. -/
theorem flat_hessian_from_mass {L k : ℝ} {o : V} {w : Scalar}
    (cw : HasCompactSupport w) (sw : ContDiff ℝ ∞ w)
    (sector : ∀ x ∈ tsupport w, let r := cartLength (x-o)
      0 < r ∧ 0 ≤ k*r ∧ 1 ≤ L-k*r ∧ k*r ≤ L-k*r) :
    (∫ x, ∑ i, ∑ j, (radialKappa L k o x*second i j w x)^2) ≤
    8688*(∫ x, (Real.exp (radialPhase L k o x)*tokamakLaplacian
      (fun y => Real.exp (-radialPhase L k o y)*w y) x)^2) +
    103968*(∫ x, zeroEnergy L k o w x) := by
  let φ := radialPhase L k o
  let K := radialKappa L k o
  let μ := radialSum 1 k o
  let F := flatConjugate φ w
  let Z := zeroEnergy L k o w
  let G := gradEnergy k o w
  let c := weightCorrection K w
  let d := fun x => (∑ i, c i i x)^2
  let e := fun x => ∑ i, ∑ j, c i j x^2
  let Y := fun x => (K x*tokamakLaplacian w x)^2
  have localK {x} (hx : x∈tsupport w) : ContDiffAt ℝ ∞ K x := by
    obtain ⟨r,h,s,_⟩ := sector x hx
    exact radial_kappa_smooth r (by linarith) (by linarith)
  have gone {x} (hx : x ∉ tsupport w) :
      w x = 0 ∧ grad w x = 0 ∧ tokamakLaplacian w x = 0 ∧ F x = 0 ∧ ∀ i j, c i j x = 0 := by
    have wz := not_mem_tsupport_iff_eventuallyEq.mp hx
    have dz (i : Fin 3) := partial_germ_zero wz i
    have gz : grad w x = 0 := funext fun i => (dz i).self_of_nhds
    have hz (i j : Fin 3) : second i j w x = 0 := (partial_germ_zero (dz j) i).self_of_nhds
    have lap : tokamakLaplacian w x = 0 := by rw [← trace_of_smooth sw]; simp only [hz,Finset.sum_const_zero]
    exact ⟨wz.self_of_nhds,gz,lap,by simp [F,flatConjugate,div_gradient_laplacian sw.contDiffAt,gz,lap,wz.self_of_nhds],
      fun i j => by simp [c,weightCorrection,coefficientTerms,wz.self_of_nhds,(dz i).self_of_nhds,(dz j).self_of_nhds]⟩
  have intTest (f : Scalar) (onTest : ∀ x∈tsupport w, ContinuousAt f x)
      (outside : ∀ x∉tsupport w, f x=0) : Integrable f := by
    apply integrate_near_test cw onTest
    intro x hx
    filter_upwards [(isClosed_tsupport (f:=w)).isOpen_compl.mem_nhds hx] with y hy using outside y hy
  have pointreg {x} (hx : x ∈ tsupport w) :
      ContinuousAt Z x ∧ ContinuousAt G x ∧ ContinuousAt F x ∧ ContinuousAt Y x ∧ ∀ i j, ContinuousAt (c i j) x := by
    obtain ⟨r,_,_,_⟩ := sector x hx
    have kw := localK hx
    have ww := sw.contDiffAt (x:=x)
    have wf := grad_smooth ww
    have sf := radial_phase_smooth L k o x r
    have gf := grad_smooth sf
    have mu := (mu_smooth (k:=k) r).continuousAt
    have X := ((dotCLM.contDiff.contDiffAt.comp x wf).clm_apply wf).continuousAt
    have g := ((dotCLM.contDiff.contDiffAt.comp x gf).clm_apply gf).continuousAt
    have gx := ((dotCLM.contDiff.contDiffAt.comp x gf).clm_apply wf).continuousAt
    have la : ContinuousAt (tokamakLaplacian w) x := by
      have eq : tokamakLaplacian w = div (grad w) := funext fun _ => (div_gradient_laplacian sw.contDiffAt).symm
      rw [eq]
      exact (div_smooth wf).continuousAt
    refine ⟨(mu.mul g).mul (ww.continuousAt.pow 2),mu.mul X,
      ((div_smooth wf).continuousAt.sub (continuousAt_const.mul gx)).add
        ((g.sub (div_smooth gf).continuousAt).mul ww.continuousAt),(kw.continuousAt.mul la).pow 2,?_⟩
    intro i j
    exact (((((smooth_d (smooth_d kw j) i).mul ww).add ((smooth_d kw j).mul (smooth_d ww i))).add
      ((smooth_d kw i).mul (smooth_d ww j))).continuousAt)
  have zi := intTest Z (fun _ hx => (pointreg hx).1) (fun _ hx => by simp [Z,zeroEnergy,(gone hx).1])
  have gi := intTest G (fun _ hx => (pointreg hx).2.1) (fun _ hx => by simp [G,gradEnergy,(gone hx).2.1])
  have fi := intTest (fun x => F x^2) (fun _ hx => (pointreg hx).2.2.1.pow 2) (fun _ hx => by simp [(gone hx).2.2.2.1])
  have yi := intTest Y (fun _ hx => (pointreg hx).2.2.2.1) (fun _ hx => by simp [Y,(gone hx).2.2.1])
  have cs {x : V} {f : Fin 3 → Scalar} (h : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i, f i y) x := by
    simp only [Fin.sum_univ_three]
    exact ((h 0).add (h 1)).add (h 2)
  have di := intTest d (fun _ hx => (cs (fun i => (pointreg hx).2.2.2.2 i i)).pow 2)
    (fun _ hx => by simp [d,(gone hx).2.2.2.2])
  have ei := intTest e (fun _ hx => cs fun i => cs fun j =>
    ((pointreg hx).2.2.2.2 i j).pow 2) (fun _ hx => by simp [e,(gone hx).2.2.2.2])
  have ug : Integrable (fun x => Z x+G x) := zi.add gi
  have point (x : V) : Y x ≤ 6*F x^2+12*(Z x+G x) ∧ d x ≤ 2880*(Z x+G x) ∧ e x ≤ 2880*(Z x+G x) := by
    by_cases hx : x ∈ tsupport w
    · obtain ⟨r,h,s,cap⟩ := sector x hx
      obtain ⟨tr,all⟩ := nine (fun i j => c i j x) (320*(Z x+G x)) (corrections w r h s cap)
      exact ⟨laplacian_bound sw r h s cap,tr.trans_eq (by ring),all.trans_eq (by ring)⟩
    · obtain ⟨wz,gz,lz,fz,cz⟩ := gone hx
      simp [Y,Z,G,zeroEnergy,gradEnergy,d,e,wz,gz,lz,fz,cz]
  have yb := integral_mono yi ((fi.const_mul 6).add (ug.const_mul 12)) (fun x => (point x).1)
  have db := integral_mono di (ug.const_mul 2880) (fun x => (point x).2.1)
  have eb := integral_mono ei (ug.const_mul 2880) (fun x => (point x).2.2)
  change (∫ x, Y x) ≤ ∫ x, 6*F x^2 + 12*(Z x+G x) at yb
  rw [integral_add (fi.const_mul 6) (ug.const_mul 12),integral_const_mul,integral_const_mul,integral_add zi gi] at yb
  simp only [integral_const_mul,integral_add zi gi] at db eb
  have gradBound : (∫ x, G x) ≤ 5*(∫ x, Z x)+(1/2)*(∫ x, F x^2) := by
    apply gradient_from_mass (φ:=φ) cw sw
    · intro x hx
      exact ⟨mu_smooth (sector x hx).1,radial_phase_smooth L k o x (sector x hx).1⟩
    · intro x hx
      obtain ⟨r,h,s,cap⟩ := sector x hx
      exact ⟨r,h,L-k*cartLength (x-o),s,cap,by
        rw [radial_phase_gradient L k o x r]
        congr 1
        ring⟩
  have recover := weighted_hessian_recovery sw cw (κ:=K) (fun _ hx => localK hx)
  change (∫ x, ∑ i, ∑ j, (K x*second i j w x)^2) ≤ 4*(∫ x, Y x)+4*(∫ x, d x)+2*(∫ x, e x) at recover
  have same (x : V) : Real.exp (φ x)*tokamakLaplacian (fun y => Real.exp (-φ y)*w y) x = F x := by
    by_cases hx : x∈tsupport w
    · exact actual_flat_conjugate (radial_phase_smooth L k o x (sector x hx).1) sw.contDiffAt
    · have eq : (fun y => Real.exp (-φ y)*w y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp [hy]
      simp [tokamakLaplacian,eq.fderiv.fderiv_eq (𝕜:=ℝ),(gone hx).2.2.2.1]
  change _ ≤ 8688*(∫ x, (Real.exp (φ x)*tokamakLaplacian (fun y => Real.exp (-φ y)*w y) x)^2) + 103968*(∫ x, Z x)
  simp_rw [same]
  linarith only [recover,gradBound,yb,db,eb]

private theorem exp_first {φ : Scalar} {x : V} (hf : DifferentiableAt ℝ φ x) (i : Fin 3) :
    cartesianPartial i (fun y => Real.exp (-φ y)) x = -Real.exp (-φ x)*cartesianPartial i φ x := by
  simp only [cartesianPartial,hf.hasFDerivAt.neg.exp.fderiv,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.neg_apply,smul_eq_mul]
  ring

private theorem exp_second {φ : Scalar} {x : V} (hf : ContDiffAt ℝ ∞ φ x) (i j : Fin 3) :
    second i j (fun y => Real.exp (-φ y)) x =
      Real.exp (-φ x)*(cartesianPartial i φ x*cartesianPartial j φ x-second i j φ x) := by
  have f1 := hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
  let E := fun y => Real.exp (-φ y)
  have germ : cartesianPartial j E =ᶠ[𝓝 x] fun y => -E y * cartesianPartial j φ y := by
    filter_upwards [f1.eventually (by simp)] with y sy using exp_first (sy.differentiableAt le_rfl) j
  have de : DifferentiableAt ℝ E x := (hf.differentiableAt (by simp)).neg.exp
  have dj := (smooth_d hf j).differentiableAt (by simp)
  have m := DFunLike.congr_fun ((de.hasFDerivAt.neg.mul dj.hasFDerivAt).fderiv) (basisVec i)
  change fderiv ℝ (cartesianPartial j E) x (basisVec i) = _
  rw [germ.fderiv_eq (𝕜:=ℝ),m]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul]
  change -E x * second i j φ x + cartesianPartial j φ x * (-cartesianPartial i E x) = _
  rw [show cartesianPartial i E x = -E x * cartesianPartial i φ x from exp_first (hf.differentiableAt (by simp)) i]
  dsimp [E]; ring

/-- Exact translation of the complete signed Cartesian two-jet, valid on
the support and at all points where the phase is smooth. -/
theorem raw_second_product {φ w : Scalar} (sw : ContDiff ℝ ∞ w)
    (localF : ∀ x ∈ tsupport w, ContDiffAt ℝ ∞ φ x) {x : V} (hx : x ∈ tsupport w) (i j : Fin 3) :
    Real.exp (φ x)*second i j (fun y => Real.exp (-φ y)*w y) x =
      second i j w x - cartesianPartial i φ x*cartesianPartial j w x - cartesianPartial j φ x*cartesianPartial i w x +
      (cartesianPartial i φ x*cartesianPartial j φ x-second i j φ x)*w x := by
  have hw := weighted_second_product sw (κ:=fun y => Real.exp (-φ y)) (fun y hy => (localF y hy).neg.exp) i j x
  rw [hw]
  simp only [weightCorrection,coefficientTerms]
  rw [exp_first ((localF x hx).differentiableAt (by simp)),exp_first ((localF x hx).differentiableAt (by simp))]
  change Real.exp (φ x)*(Real.exp (-φ x)*second i j w x +(second i j (fun y => Real.exp (-φ y)) x*w x+_+_))=_
  rw [exp_second (localF x hx)]
  have inv : Real.exp (φ x)*Real.exp (-φ x)=1 := by rw [← Real.exp_add]; simp
  linear_combination (second i j w x - cartesianPartial i φ x*cartesianPartial j w x -
    cartesianPartial j φ x*cartesianPartial i w x + (cartesianPartial i φ x*cartesianPartial j φ x-second i j φ x)*w x)*inv

private theorem phase_second_bound {L k : ℝ} {o x : V}
    (hr : 0 < cartLength (x-o)) (hh : 0 ≤ k*cartLength (x-o)) (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o))
    (i j : Fin 3) :
    |second i j (radialPhase L k o) x| ≤ 2*(L-k*cartLength (x-o))/cartLength (x-o)^2 := by
  let φ := radialPhase L k o
  have r := (radial_weight_data L k o x hr hh cap).2 (basisVec i)
  have df := (grad_smooth (radial_phase_smooth L k o x hr)).differentiableAt (by simp)
  have d := DFunLike.congr_fun (((ContinuousLinearMap.proj j : V →L[ℝ] ℝ).hasFDerivAt.comp x df.hasFDerivAt).fderiv) (basisVec i)
  change second i j φ x = fderiv ℝ (grad φ) x (basisVec i) j at d
  rw [d]
  exact (coord_le _ j).trans (by simpa [cartLength,basisVec] using r)

/-- Pointwise raw Hessian recovery using the same zeroth and first
energies as the integrated estimate. -/
theorem raw_component_recovery {L k : ℝ} {o x : V} {w : Scalar} (sw : ContDiff ℝ ∞ w)
    (sector : ∀ y ∈ tsupport w, let r := cartLength (y-o)
      0 < r ∧ 0 ≤ k*r ∧ 1 ≤ L-k*r ∧ k*r ≤ L-k*r) (hx : x∈tsupport w) (i j : Fin 3) :
    let K := radialKappa L k o x
    let φ := radialPhase L k o
    (K*(Real.exp (φ x)*second i j (fun y => Real.exp (-φ y)*w y) x))^2 ≤
      2*(K*second i j w x)^2 + 36*(zeroEnergy L k o w x+gradEnergy k o w x) := by
  intro K φ
  obtain ⟨hr,hh,hs,cap⟩ := sector x hx
  let r := cartLength (x-o)
  let s := L-k*r
  let X := cartLength (grad w x)
  let V0 := s^2*(K/r^2*|w x|)
  let V1 := s*(K/r*X)
  have kn : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hs)
  have gn (j : Fin 3) : |cartesianPartial j φ x| ≤ s/r :=
    (coord_le (grad φ x) j).trans (radial_weight_data L k o x hr hh cap).1.le
  have gx (j : Fin 3) : |cartesianPartial j w x| ≤ X := coord_le (grad w x) j
  have term (i j : Fin 3) : |K*(cartesianPartial i φ x*cartesianPartial j w x)| ≤ V1 := by
    simp only [abs_mul,abs_of_nonneg kn]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (gn i) (gx j) (abs_nonneg _) (div_nonneg (zero_le_one.trans hs) hr.le)) kn).trans_eq (by dsimp [V1]; ring)
  have ab : |cartesianPartial i φ x*cartesianPartial j φ x| ≤ (s/r)^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (gn i) (gn j) (abs_nonneg _) (div_nonneg (zero_le_one.trans hs) hr.le)
  have ss : s ≤ s^2 := by change 1 ≤ s at hs; nlinarith only [hs,sq_nonneg (s-1)]
  have q : |cartesianPartial i φ x*cartesianPartial j φ x-second i j φ x| ≤ 3*s^2/r^2 := by
    apply (abs_sub _ _).trans
    apply (add_le_add ab (phase_second_bound hr hh cap i j)).trans
    calc
      _ = (s^2+2*s)/r^2 := by change _ + 2*s/r^2 = _; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [ss]) (sq_nonneg r)
  have mass : |K*((cartesianPartial i φ x*cartesianPartial j φ x-second i j φ x)*w x)| ≤ 3*V0 := by
    simp only [abs_mul,abs_of_nonneg kn]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (abs_nonneg _)) kn).trans_eq (by dsimp [V0]; ring)
  let D := K*(Real.exp (φ x)*second i j (fun y => Real.exp (-φ y)*w y) x)
  let A := K*second i j w x
  have diff : |D-A| ≤ 2*V1+3*V0 := by
    have eq := raw_second_product sw (φ:=φ) (fun y hy => radial_phase_smooth L k o y (sector y hy).1) hx i j
    have expr : D-A = -(K*(cartesianPartial i φ x*cartesianPartial j w x)) - K*(cartesianPartial j φ x*cartesianPartial i w x) +
        K*((cartesianPartial i φ x*cartesianPartial j φ x-second i j φ x)*w x) := by dsimp [D,A]; rw [eq]; ring
    rw [expr]
    apply (abs_add_le _ _).trans
    apply (add_le_add_right (abs_sub _ _) _).trans
    rw [abs_neg]
    linarith only [term i j,term j i,mass]
  have power := pow_le_pow_left₀ (abs_nonneg _) diff 2
  rw [sq_abs] at power
  obtain ⟨G,Z⟩ := density_scalings w hr hh hs cap
  have zero : zeroEnergy L k o w x = V0^2 := Z.trans (by dsimp [V0,s,K,r]; ring)
  have one : gradEnergy k o w x = V1^2 := G.trans (by dsimp [V1,s,K,r,X]; ring)
  rw [zero,one]
  change D^2 ≤ 2*A^2+36*(V0^2+V1^2)
  nlinarith only [power,sq_nonneg (2*V1-3*V0),sq_nonneg (D-2*A),sq_nonneg V1]

/-- The left side now differentiates the unconjugated test itself. Its
exponential weight is outside the derivatives on both sides. -/
theorem raw_hessian_from_mass {L k : ℝ} {o : V} {w : Scalar} (cw : HasCompactSupport w) (sw : ContDiff ℝ ∞ w)
    (sector : ∀ x ∈ tsupport w, let r := cartLength (x-o)
      0 < r ∧ 0 ≤ k*r ∧ 1 ≤ L-k*r ∧ k*r ≤ L-k*r) :
    let K := radialKappa L k o
    let φ := radialPhase L k o
    let u := fun y => Real.exp (-φ y)*w y
    (∫ x, ∑ i, ∑ j, (K x*(Real.exp (φ x)*second i j u x))^2) ≤
      17538*(∫ x, (Real.exp (φ x)*tokamakLaplacian u x)^2) + 209880*(∫ x, zeroEnergy L k o w x) := by
  intro K φ u
  let Z := zeroEnergy L k o w
  let G := gradEnergy k o w
  let P := fun x => Real.exp (φ x)*tokamakLaplacian u x
  let J := fun x => ∑ i, ∑ j, (K x*second i j w x)^2
  let R := fun x => ∑ i, ∑ j, (K x*(Real.exp (φ x)*second i j u x))^2
  have wzero (x : V) (hx : x∉tsupport w) := not_mem_tsupport_iff_eventuallyEq.mp hx
  have uzero {x : V} (hx : x∉tsupport w) : u =ᶠ[𝓝 x] 0 := (wzero x hx).mono fun y hy => by simp [u,hy]
  have gz {x : V} (hx : x∉tsupport w) : grad w x=0 := funext fun i => (partial_germ_zero (wzero x hx) i).self_of_nhds
  have seq0 {f : Scalar} {x : V} (h : f =ᶠ[𝓝 x] 0) (i j : Fin 3) : second i j f x=0 :=
    (partial_germ_zero (partial_germ_zero h j) i).self_of_nhds
  have sf {x : V} (hx : x∈tsupport w) : ContDiffAt ℝ ∞ φ x := radial_phase_smooth _ _ _ _ (sector x hx).1
  have sk {x : V} (hx : x∈tsupport w) : ContDiffAt ℝ ∞ K x := by
    obtain ⟨r,h,s,_⟩ := sector x hx
    exact radial_kappa_smooth r (by linarith) (by linarith)
  have zs {x : V} (hx : x∉tsupport w) : Z x=0 := by simp [Z,zeroEnergy,(wzero x hx).self_of_nhds]
  have gs {x : V} (hx : x∉tsupport w) : G x=0 := by simp [G,gradEnergy,gz hx]
  have js {x : V} (hx : x∉tsupport w) : J x=0 := by simp [J,seq0 (wzero x hx)]
  have rs {x : V} (hx : x∉tsupport w) : R x=0 := by simp [R,seq0 (uzero hx)]
  have integrable (f : Scalar) (ring : ∀ x∈tsupport w, ContinuousAt f x) (off : ∀ x∉tsupport w, f x=0) : Integrable f := by
    apply integrate_near_test cw ring
    intro x hx
    filter_upwards [(isClosed_tsupport (f:=w)).isOpen_compl.mem_nhds hx] with y hy using off y hy
  have zi := integrable Z (fun x hx =>
    (((mu_smooth (k:=k) (sector x hx).1).mul ((dotCLM.contDiff.contDiffAt.comp x (grad_smooth (sf hx))).clm_apply
      (grad_smooth (sf hx)))).mul (sw.contDiffAt.pow 2)).continuousAt) (fun _ => zs)
  have gi := integrable G (fun x hx =>
    ((mu_smooth (k:=k) (sector x hx).1).mul ((dotCLM.contDiff.contDiffAt.comp x (grad_smooth (sw.contDiffAt (x:=x)))).clm_apply
      (grad_smooth (sw.contDiffAt (x:=x))))).continuousAt) (fun _ => gs)
  have cs {x : V} {f : Fin 3 → Scalar} (h : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i, f i y) x := by
    simp only [Fin.sum_univ_three]
    exact ((h 0).add (h 1)).add (h 2)
  have ji := integrable J (fun _ hx => cs fun i => cs fun j => (((sk hx).mul (smooth_d (smooth_d sw.contDiffAt j) i)).pow 2).continuousAt)
    (fun _ => js)
  have ri := integrable R (fun x hx => cs fun i => cs fun j =>
    (((sk hx).mul ((sf hx).exp.mul (smooth_d (smooth_d ((sf hx).neg.exp.mul sw.contDiffAt) j) i))).pow 2).continuousAt)
    (fun _ => rs)
  have point (x : V) : R x ≤ 2*J x+324*(Z x+G x) := by
    by_cases hx : x∈tsupport w
    · calc
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (2*(K x*second i j w x)^2 + 36*(Z x+G x)) :=
           Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => raw_component_recovery sw sector hx i j
        _ = _ := by simp [J,Finset.sum_add_distrib,← Finset.mul_sum]; ring
    · rw [rs hx,js hx,zs hx,gs hx]; norm_num
  have ug : Integrable (fun x => Z x+G x) := zi.add gi
  have cmp := integral_mono ri ((ji.const_mul 2).add (ug.const_mul 324)) point
  change (∫ x, R x) ≤ ∫ x, 2*J x+324*(Z x+G x) at cmp
  rw [integral_add (ji.const_mul 2) (ug.const_mul 324),integral_const_mul,integral_const_mul,integral_add zi gi] at cmp
  have same (x : V) : P x = flatConjugate φ w x := by
    by_cases hx : x∈tsupport w
    · exact actual_flat_conjugate (sf hx) sw.contDiffAt
    · have df : grad w =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (f:=w)).isOpen_compl.mem_nhds hx] with y hy using gz hy
      simp [P,tokamakLaplacian,(uzero hx).fderiv.fderiv_eq (𝕜:=ℝ),flatConjugate,div,fieldJet,Matrix.trace,
        Matrix.diag,df.fderiv_eq (𝕜:=ℝ),gz hx,(wzero x hx).self_of_nhds]
  have gradB : (∫ x, G x) ≤ 5*(∫ x, Z x)+(1/2)*(∫ x, P x^2) := by
    simp_rw [same]
    apply gradient_from_mass (φ:=φ) cw sw (fun x hx => ⟨mu_smooth (sector x hx).1,sf hx⟩)
    intro x hx
    obtain ⟨r,h,s,cap⟩ := sector x hx
    exact ⟨r,h,_,s,cap,by rw [radial_phase_gradient L k o x r]; congr 1; ring⟩
  have hess : (∫ x, J x) ≤ 8688*(∫ x, P x^2)+103968*(∫ x, Z x) := flat_hessian_from_mass cw sw sector
  change (∫ x, R x) ≤ 17538*(∫ x, P x^2)+209880*(∫ x, Z x)
  linarith only [cmp,gradB,hess]

#print axioms radial_kappa_smooth
#print axioms radial_kappa_derivative_bounds
#print axioms flat_hessian_from_mass
#print axioms raw_second_product
#print axioms raw_component_recovery
#print axioms raw_hessian_from_mass
end T1RadialHessian
