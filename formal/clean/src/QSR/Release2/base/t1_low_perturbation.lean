import QSR.TokamakHighPhysical
import QSR.TokamakHessianEnergy
import Mathlib.Algebra.Order.Chebyshev

/-! Low-curvature absorption on the support of a raw scalar test. The error is
the contraction of the actual physical matrix with its nine Cartesian second
derivatives. All integrals below use physical three-dimensional Lebesgue measure. -/
noncomputable section
namespace T1LowPerturbation
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakHessianEnergy QSR.TokamakScalarCommutator
open Set MeasureTheory Filter Matrix
open scoped ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private physical_norm_bounds from QSR.TokamakCutoffDecay
open private trace_of_smooth partial_germ_zero smooth_d from QSR.TokamakHessianEnergy
open private integrate_near_test from QSR.TokamakRellich

/-- Uniform in L and in the radius throughout h=aLr ≤ Q. The frequency N can
be the radial slope L-h or another positive frequency at most L. -/
theorem low_radius_ratio {a L r N M Q : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hM : 0 ≤ M) (cap : N ≤ L) (low : (a*L)*r ≤ Q) :
    M*r*N/Real.sqrt (1+(a*L)*r) ≤ M/a*Real.sqrt Q := by
  let h := (a*L)*r
  have hn : 0 ≤ h := mul_nonneg (mul_nonneg ha.le hL) hr
  have hh := Real.mul_self_sqrt hn
  have sh := Real.sqrt_le_sqrt (show h ≤ 1+h by linarith)
  have sq := Real.sqrt_le_sqrt low
  have k : h ≤ Real.sqrt Q * Real.sqrt (1+h) := by
    calc
      h = Real.sqrt h * Real.sqrt h := hh.symm
      _ ≤ Real.sqrt Q * Real.sqrt (1+h) := mul_le_mul sq sh (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (div_le_iff₀ (Real.sqrt_pos.2 (show 0 < 1+h by linarith))).2
  calc
    M*r*N ≤ M*r*L := mul_le_mul_of_nonneg_left cap (mul_nonneg hM hr)
    _ = (M/a)*h := by dsimp [h]; field_simp; ring
    _ ≤ (M/a)*(Real.sqrt Q*Real.sqrt (1+h)) := mul_le_mul_of_nonneg_left k (div_nonneg hM ha.le)
    _ = _ := by ring

/-- A radius-independent explicit choice of a meets both the physical ball
threshold and the squared absorption budget. -/
theorem low_weight_choice {M C Q : ℝ} (mp : 0 ≤ M) (cp : 0 ≤ C) :
    let a := max (128*M+1) (6*M*Real.sqrt C*Real.sqrt Q)
    0 < a ∧ 128*M+1 ≤ a ∧ 36*C*(M/a*Real.sqrt Q)^2 ≤ 1 := by
  intro a
  have al : 128*M+1 ≤ a := le_max_left _ _
  have ar : 6*M*Real.sqrt C*Real.sqrt Q ≤ a := le_max_right _ _
  have ap : 0 < a := by linarith
  refine ⟨ap,al,?_⟩
  have rs : (6*M*Real.sqrt C*Real.sqrt Q)^2 ≤ a^2 :=
    pow_le_pow_left₀ (by positivity) ar 2
  have eq : 36*C*(M/a*Real.sqrt Q)^2 = (6*M*Real.sqrt C*Real.sqrt Q)^2/a^2 := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt cp]
    ring
  rw [eq,div_le_iff₀ (sq_pos_of_pos ap),one_mul]
  exact rs

private theorem entry_bound {A : Jet} {D : V →L[ℝ] Jet} {δ M : ℝ}
    (ctrl : MatrixControl A D δ M) (i j : Fin 3) : |(A-1) i j| ≤ δ := by
  let w := (A-1) *ᵥ basisVec j
  have coord : |w i| ≤ cartLength w := (norm_le_pi_norm w i).trans (physical_norm_bounds w).1
  have unit : cartLength (basisVec j) = 1 := by simp [cartLength,basisVec]
  have pw : cartLength w ≤ δ := by simpa only [w,sub_mulVec,one_mulVec,unit,mul_one] using ctrl.perturb (basisVec j)
  have wj : w i = (A-1) i j := by change ((A-1) i ⬝ᵥ (Pi.single j 1)) = _; simp
  simpa only [wj] using coord.trans pw

def physicalPrincipal (B : Field) (p α : Scalar) :=
  tokamakPrincipalAction (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α))

private theorem physical_matrix (B : Field) (p α : Scalar) {u : Scalar} (su : ContDiff ℝ ∞ u) (x : V) :
    physicalPrincipal B p α u x = ∑ i, ∑ j, tokamakPrincipalMatrix B p α x i j * second i j u x :=
  (tokamak_principal_second_sum B p α ((su.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)).contDiffAt)).symm

private theorem nine_sq (v : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, v i j)^2 ≤ 9*(∑ i, ∑ j, (v i j)^2) := by
  have three (f : Fin 3 → ℝ) : (∑ i, f i)^2 ≤ 3*(∑ i, (f i)^2) := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f))
  calc
    _ ≤ 3 * ∑ i, (∑ j, v i j)^2 := three _
    _ ≤ 3 * ∑ i, 3 * ∑ j, (v i j)^2 := by gcongr with i; exact three _
    _ = _ := by rw [← Finset.mul_sum]; ring

def hessianLayer (K : ℝ) (φ : ℝ) (u : Scalar) (x : V) :=
  ∑ i, ∑ j, (K*(Real.exp φ * second i j u x))^2

/-- The factor 9 is in the *squared* inequality: Cauchy--Schwarz is applied
to the nine entries of (A-I):D²u. No conjugated derivatives occur. -/
theorem low_raw_operator_error {B : Field} {p α u : Scalar} {x : V} {a L r N M Q : ℝ}
    (su : ContDiff ℝ ∞ u) (φ : ℝ)
    (ctrl : MatrixControl (tokamakPrincipalMatrix B p α x) (fderiv ℝ (tokamakPrincipalMatrix B p α) x) (M*r) M)
    (ha : 0 < a) (hL : 0 ≤ L) (hr : 0 ≤ r) (np : 0 < N) (cap : N ≤ L) (low : (a*L)*r ≤ Q) :
    (Real.exp φ*(physicalPrincipal B p α u x - tokamakLaplacian u x))^2 ≤
      9*(M/a*Real.sqrt Q)^2*hessianLayer (Real.sqrt (1+(a*L)*r)/N) φ u x := by
  let A := tokamakPrincipalMatrix B p α x
  let β := M/a*Real.sqrt Q
  let K := Real.sqrt (1+(a*L)*r)/N
  have hn : 0 ≤ (a*L)*r := by positivity
  have sqrtp : 0 < Real.sqrt (1+(a*L)*r) := Real.sqrt_pos.2 (by linarith)
  have rb : M*r ≤ β*K := by
    have rat := (div_le_iff₀ sqrtp).mp (low_radius_ratio ha hL hr ctrl.bound cap low)
    dsimp only [β,K]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ np).2 rat
  have rep : Real.exp φ * (physicalPrincipal B p α u x - tokamakLaplacian u x) =
      ∑ i, ∑ j, (A-1) i j*(Real.exp φ*second i j u x) := by
    rw [physical_matrix B p α su,← trace_of_smooth su]
    dsimp only [A]
    simp [Fin.sum_univ_three,Matrix.one_apply]
    ring
  rw [rep]
  have one (i j : Fin 3) : ((A-1) i j*(Real.exp φ*second i j u x))^2 ≤
      β^2*(K*(Real.exp φ*second i j u x))^2 := by
    have bd : ((A-1) i j)^2 ≤ (β*K)^2 := sq_le_sq'
      (by linarith only [neg_abs_le ((A-1) i j), (entry_bound ctrl i j).trans rb])
      ((le_abs_self _).trans ((entry_bound ctrl i j).trans rb))
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right bd (sq_nonneg _)).trans_eq (by ring)
  calc
    _ ≤ 9*∑ i, ∑ j, ((A-1) i j*(Real.exp φ*second i j u x))^2 := nine_sq _
    _ ≤ 9*∑ i, ∑ j, β^2*(K*(Real.exp φ*second i j u x))^2 := by gcongr with i _ j; exact one i j
    _ = _ := by simp only [hessianLayer,← Finset.mul_sum]; ring

/-- Raw mass, gradient and Hilbert--Schmidt Hessian energies, summed after
integrating the three nonnegative densities against physical volume. -/
def rawThreeEnergy (a L : ℝ) (o : V) (N φ u : Scalar) : ℝ :=
  let r := fun x => cartLength (x-o)
  let g := fun x => Real.sqrt (1+(a*L)*r x)
  (∫ x, ((N x*g x/r x^2)*(Real.exp (φ x)*u x))^2) +
  (∫ x, ∑ i, ((g x/r x)*(Real.exp (φ x)*cartesianPartial i u x))^2) +
  (∫ x, hessianLayer (g x/N x) (φ x) u x)

private theorem hessian_le_three (a L : ℝ) (o : V) (N φ u : Scalar) :
    (∫ x, hessianLayer (Real.sqrt (1+(a*L)*cartLength (x-o))/N x) (φ x) u x) ≤
    rawThreeEnergy a L o N φ u := by
  unfold rawThreeEnergy
  apply le_add_of_nonneg_left
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem zero_second {u : Scalar} {x : V} (hx : x ∉ tsupport u) (i j : Fin 3) : second i j u x = 0 :=
  (partial_germ_zero (partial_germ_zero (not_mem_tsupport_iff_eventuallyEq.mp hx) j) i).self_of_nhds

private theorem integr_near {u F : Scalar} (cu : HasCompactSupport u)
    (near : ∀ x ∈ tsupport u, ContinuousAt F x) (off : ∀ x ∉ tsupport u, F x=0) : Integrable F := by
  apply integrate_near_test cu near
  intro x hx
  filter_upwards [isClosed_tsupport (f:=u) |>.isOpen_compl |>.mem_nhds hx] with y hy
  exact off y hy

private theorem sum_cont {x : V} {f : Fin 3 → Scalar} (hf : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i, f i y) x := by
  simpa only [Fin.sum_univ_three] using ((hf 0).add (hf 1)).add (hf 2)

/-- For compact smooth low-region tests, absorb the actual second-order coefficient
error. The flat estimate is for this very test and weight; its constant C is
a squared-energy constant. There are no integrability assumptions. -/
theorem low_three_layer_absorption {B : Field} {p α u N φ : Scalar} {o : V} {a L M Q C : ℝ}
    (cu : HasCompactSupport u) (su : ContDiff ℝ ∞ u) (ha : 0 < a) (hL : 0 ≤ L) (hc : 0 ≤ C)
    (budget : 36*C*(M/a*Real.sqrt Q)^2 ≤ 1)
    (region : ∀ x ∈ tsupport u, let r := cartLength (x-o)
      let A := tokamakPrincipalMatrix B p α
      0 < N x ∧ N x ≤ L ∧ (a*L)*r ≤ Q ∧ ContinuousAt N x ∧ ContinuousAt φ x ∧
      ContinuousAt A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*r) M)
    (flat : rawThreeEnergy a L o N φ u ≤ C*(∫ x, (Real.exp (φ x)*tokamakLaplacian u x)^2)) :
    rawThreeEnergy a L o N φ u ≤ 4*C*(∫ x, (Real.exp (φ x)*physicalPrincipal B p α u x)^2) := by
  let A := tokamakPrincipalMatrix B p α
  let K := fun x => Real.sqrt (1+(a*L)*cartLength (x-o))/N x
  let J := fun x => hessianLayer (K x) (φ x) u x
  let F := fun x => Real.exp (φ x)*tokamakLaplacian u x
  let P := fun x => Real.exp (φ x)*physicalPrincipal B p α u x
  let β := M/a*Real.sqrt Q
  have dc (i j : Fin 3) : Continuous (second i j u) := (smooth_d (smooth_d su j) i).continuous
  have cr : Continuous fun x : V => cartLength (x-o) := by unfold cartLength; fun_prop
  have gone (x : V) (hx : x∉tsupport u) : J x=0 ∧ F x=0 ∧ P x=0 := by
    have z := zero_second hx
    simp [J,F,P,hessianLayer,← trace_of_smooth su,physical_matrix B p α su,z]
  have regs (x : V) (hx : x∈tsupport u) : ContinuousAt J x ∧ ContinuousAt F x ∧ ContinuousAt P x := by
    obtain ⟨np,_,_,nc,ph,ac,_⟩ := region x hx
    have kc : ContinuousAt K x := ((continuousAt_const.add (continuousAt_const.mul cr.continuousAt)).sqrt).div nc np.ne'
    have wc := Real.continuous_exp.continuousAt.comp ph
    have mat (i j : Fin 3) : ContinuousAt (fun y => A y i j) x := by
      exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp ac)
    have lap : (tokamakLaplacian u) = fun y => ∑ i, second i i u y := funext fun y => (trace_of_smooth su y).symm
    have phys : physicalPrincipal B p α u = fun y => ∑ i, ∑ j, A y i j * second i j u y :=
      funext (physical_matrix B p α su)
    refine ⟨sum_cont fun i => sum_cont fun j => (kc.mul (wc.mul (dc i j).continuousAt)).pow 2,?_,?_⟩
    · change ContinuousAt (fun y => Real.exp (φ y)*tokamakLaplacian u y) x
      rw [lap]
      exact wc.mul (sum_cont fun i => (dc i i).continuousAt)
    · change ContinuousAt (fun y => Real.exp (φ y)*physicalPrincipal B p α u y) x
      rw [phys]
      exact wc.mul (sum_cont fun i => sum_cont fun j => (mat i j).mul (dc i j).continuousAt)
  have pint : Integrable (fun x => (P x)^2) :=
    integr_near cu (fun x hx => (regs x hx).2.2.pow 2) (fun x hx => by simp [(gone x hx).2.2])
  have fint : Integrable (fun x => (F x)^2) :=
    integr_near cu (fun x hx => (regs x hx).2.1.pow 2) (fun x hx => by simp [(gone x hx).2.1])
  have jint : Integrable J := integr_near cu (fun x hx => (regs x hx).1) (fun x hx => (gone x hx).1)
  have point (x : V) : (F x)^2 ≤ 2*(P x)^2+(18*β^2)*J x := by
    by_cases hx : x ∈ tsupport u
    · obtain ⟨np,cap,low,_,_,_,ctrl⟩ := region x hx
      have bd := low_raw_operator_error su (φ x) ctrl ha hL (Real.sqrt_nonneg _) np cap low
      change (Real.exp (φ x)*(physicalPrincipal B p α u x - tokamakLaplacian u x))^2 ≤ 9*β^2*J x at bd
      rw [mul_sub] at bd
      change (P x - F x)^2 ≤ 9*β^2*J x at bd
      nlinarith only [bd,sq_nonneg (2*P x - F x)]
    · obtain ⟨j,f,p0⟩ := gone x hx
      simp [j,f,p0]
  have ib := integral_mono fint ((pint.const_mul 2).add (jint.const_mul (18*β^2))) point
  simp only [Pi.add_apply] at ib
  rw [integral_add (pint.const_mul 2) (jint.const_mul (18*β^2)),integral_const_mul,integral_const_mul] at ib
  let E := rawThreeEnergy a L o N φ u
  have hess : (∫ x, J x) ≤ E := hessian_le_three a L o N φ u
  have jpos : ∀ x, 0 ≤ J x := fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have epos : 0 ≤ E := (integral_nonneg jpos).trans hess
  have last : E ≤ 2*C*(∫ x, (P x)^2)+(18*C*β^2)*E := by
    calc
      _ ≤ C*(∫ x, (F x)^2) := flat
      _ ≤ C*(2*(∫ x, (P x)^2)+(18*β^2)*(∫ x, J x)) := mul_le_mul_of_nonneg_left ib hc
      _ ≤ C*(2*(∫ x, (P x)^2)+(18*β^2)*E) := by gcongr
      _ = _ := by ring
  have small := mul_le_mul_of_nonneg_right budget epos
  change 36*C*β^2*E ≤ 1*E at small
  change E ≤ 4*C*(∫ x, (P x)^2)
  linarith only [last,small]

/-- The equilibrium supplies the original covector correction α, the radii and
the matrix control uniformly before the large parameter L is chosen. On this
same physical patch the low estimate applies to every compactly supported raw
test, for the phase -L log r + aLr and any continuous positive frequency N≤L.
The fourth-order bound is returned for the same α. -/
theorem strongQS_axis_low_perturbation {Ω : Set V} {B v : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ v) :
    ∃ α : Scalar, ∀ o ∈ closure Ω, grad ψ o=0 →
      ∃ M C₄ : ℝ, 0 < M ∧ 0 < C₄ ∧ ∀ a : ℝ, 128*M+1 ≤ a →
        ∃ R > 0, R ≤ 1/(2*a) ∧
        (∀ x, cartLength (x-o)<R → x∈Ω ∧ TokamakFourthOrderBounds B p α x C₄ ∧
          ContDiffAt ℝ ∞ (tokamakPrincipalMatrix B p α) x ∧
          MatrixControl (tokamakPrincipalMatrix B p α x) (fderiv ℝ (tokamakPrincipalMatrix B p α) x)
            (M*cartLength (x-o)) M) ∧
        ∀ (L Q C : ℝ) (N u : Scalar), 0 < L → 0 ≤ C → 36*C*(M/a*Real.sqrt Q)^2 ≤ 1 →
          HasCompactSupport u → ContDiff ℝ ∞ u →
          (∀ x ∈ tsupport u, let r := cartLength (x-o)
            0 < r ∧ r < R ∧ (a*L)*r ≤ Q ∧ 0 < N x ∧ N x ≤ L ∧ ContinuousAt N x) →
          let φ := radialPhase L (a*L) o
          rawThreeEnergy a L o N φ u ≤ C*(∫ x, (Real.exp (φ x)*tokamakLaplacian u x)^2) →
          rawThreeEnergy a L o N φ u ≤ 4*C*(∫ x, (Real.exp (φ x)*physicalPrincipal B p α u x)^2) := by
  obtain ⟨α,ax⟩ := strongQS_axis_weight_ball ho he hq
  refine ⟨α,?_⟩
  intro o oh oz
  obtain ⟨M,C₄,mp,cp,rad⟩ := ax o oh oz
  refine ⟨M,C₄,mp,cp,?_⟩
  intro a large
  obtain ⟨R,rp,cap,data⟩ := rad a large
  refine ⟨R,rp,cap,?_,?_⟩
  · intro x hx
    obtain ⟨mem,bounds,sm,ctrl,_⟩ := data x hx
    exact ⟨mem,bounds,sm,ctrl⟩
  intro L Q C N u lp hc budget cu su sector φ flat
  refine low_three_layer_absorption cu su (by linarith only [mp,large]) lp.le hc budget ?_ flat
  intro x hx
  obtain ⟨rr,ball,low,np,nl,cont⟩ := sector x hx
  obtain ⟨_,_,sm,ctrl,_⟩ := data x ball
  exact ⟨np,nl,low,cont,(radial_phase_smooth L (a*L) o x rr).continuousAt,sm.continuousAt,ctrl⟩

#print axioms low_radius_ratio
#print axioms low_weight_choice
#print axioms low_raw_operator_error
#print axioms low_three_layer_absorption
#print axioms strongQS_axis_low_perturbation
end T1LowPerturbation
