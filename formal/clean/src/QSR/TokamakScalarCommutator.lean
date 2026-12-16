import QSR.Target
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.DeriveFintype

/-! Exact Cartesian expansion of the commutator of two scalar linear
differential operators of order at most two. Coefficients and field are only
required to be smooth on the specified open physical set. -/
noncomputable section
namespace QSR.TokamakScalarCommutator
open QSR.LocalJet QSR.Target Set Finset
open scoped ContDiff Topology

def cartesianPartial (i : Fin 3) (f : Scalar) (x : V) : ℝ :=
  fderiv ℝ f x (basisVec i)

/-- Ordered second derivatives allow a general non-divergence coefficient
matrix, with optional first order and zeroth order terms. -/
inductive CartesianTerm where
  | value
  | first (i : Fin 3)
  | second (i j : Fin 3)
  deriving DecidableEq, Fintype

def derivative : CartesianTerm → Scalar → Scalar
  | .value, f => f
  | .first i, f => cartesianPartial i f
  | .second i j, f => cartesianPartial i (cartesianPartial j f)

abbrev Coefficients := CartesianTerm → Scalar

def scalarOperator (a : Coefficients) (f : Scalar) (x : V) : ℝ :=
  ∑ t, a t x * derivative t f x

/-- All terms in D_t(bv) in which at least one derivative hits b. -/
def coefficientTerms : CartesianTerm → Scalar → Scalar → Scalar
  | .value, _, _ => 0
  | .first i, b, v => fun x => cartesianPartial i b x * v x
  | .second i j, b, v => fun x =>
    cartesianPartial i (cartesianPartial j b) x * v x +
    cartesianPartial j b x * cartesianPartial i v x +
    cartesianPartial i b x * cartesianPartial j v x

section
variable {Ω : Set V} (op : IsOpen Ω)
include op

private theorem smooth_partial {f : Scalar} (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin 3) :
    ContDiffOn ℝ ∞ (cartesianPartial i f) Ω := by
  intro x hx
  exact (((hf.contDiffAt (op.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

private theorem smooth_derivative {f : Scalar} (hf : ContDiffOn ℝ ∞ f Ω) (t : CartesianTerm) :
    ContDiffOn ℝ ∞ (derivative t f) Ω := by
  cases t with
  | value => exact hf
  | first i => exact smooth_partial op hf i
  | second i j => exact smooth_partial op (smooth_partial op hf j) i

private theorem partial_congr {f g : Scalar} (h : EqOn f g Ω) (i : Fin 3) :
    EqOn (cartesianPartial i f) (cartesianPartial i g) Ω := fun _ hx =>
  DFunLike.congr_fun ((h.eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)) (basisVec i)

private theorem partial_commute {f : Scalar} (hf : ContDiffOn ℝ ∞ f Ω) (i j : Fin 3) :
    EqOn (cartesianPartial i (cartesianPartial j f)) (cartesianPartial j (cartesianPartial i f)) Ω := by
  intro x hx
  have sm := hf.contDiffAt (op.mem_nhds hx)
  have d := (sm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have eval (k : Fin 3) : fderiv ℝ (cartesianPartial k f) x =
      (ContinuousLinearMap.apply ℝ ℝ (basisVec k)).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (basisVec k)).hasFDerivAt.comp x d.hasFDerivAt).fderiv
  change fderiv ℝ (cartesianPartial j f) x _ = fderiv ℝ (cartesianPartial i f) x _
  rw [eval,eval]
  exact (sm.of_le (m := 2) (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).isSymmSndFDerivAt
    (by simp) (basisVec i) (basisVec j)

private theorem partial_derivative_commute {f : Scalar} (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin 3)
    (t : CartesianTerm) : EqOn (cartesianPartial i (derivative t f)) (derivative t (cartesianPartial i f)) Ω := by
  cases t with
  | value => exact fun _ _ => rfl
  | first k => exact partial_commute op hf i k
  | second k l =>
    exact (partial_commute op (smooth_partial op hf l) i k).trans
      (partial_congr op (partial_commute op hf i l) k)

/-- In particular the two blocks in a fourth Cartesian partial derivative can
be exchanged as actual mixed Fréchet derivatives on every point of the open set. -/
theorem cartesian_derivatives_commute {f : Scalar} (hf : ContDiffOn ℝ ∞ f Ω)
    (t w : CartesianTerm) : EqOn (derivative t (derivative w f)) (derivative w (derivative t f)) Ω := by
  cases t with
  | value => exact fun _ _ => rfl
  | first i => exact partial_derivative_commute op hf i w
  | second i j =>
    exact (partial_congr op (partial_derivative_commute op hf j w) i).trans
      (partial_derivative_commute op (smooth_partial op hf j) i w)

private theorem partial_add {f g : Scalar} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (i : Fin 3) : EqOn (cartesianPartial i (fun q => f q + g q))
      (fun q => cartesianPartial i f q + cartesianPartial i g q) Ω := by
  intro x hx
  simp [cartesianPartial, fderiv_add ((hf.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))]

private theorem partial_mul {f g : Scalar} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (i : Fin 3) : EqOn (cartesianPartial i (fun q => f q * g q))
      (fun q => cartesianPartial i f q * g q + f q * cartesianPartial i g q) Ω := by
  intro x hx
  simp only [cartesianPartial, fderiv_mul ((hf.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)), ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

private theorem derivative_mul {f g : Scalar} (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (t : CartesianTerm) : EqOn (derivative t (fun q => f q*g q))
      (fun q => coefficientTerms t f g q + f q * derivative t g q) Ω := by
  cases t with
  | value => intro x _; simp [coefficientTerms,derivative]
  | first i => exact partial_mul op hf hg i
  | second i j =>
    intro x hx
    have step := partial_congr op (partial_mul op hf hg j) i hx
    have sum := partial_add op ((smooth_partial op hf j).mul hg) (hf.mul (smooth_partial op hg j)) i hx
    have da := partial_mul op (smooth_partial op hf j) hg i hx
    have db := partial_mul op hf (smooth_partial op hg j) i hx
    change cartesianPartial i (cartesianPartial j (fun q => f q * g q)) x = _
    rw [step, sum]
    dsimp only
    rw [da, db]
    simp only [coefficientTerms,derivative]
    ring

private theorem partial_sum (v : CartesianTerm → Scalar) (hv : ∀ t, ContDiffOn ℝ ∞ (v t) Ω)
    (i : Fin 3) : EqOn (cartesianPartial i (fun q => ∑ t, v t q))
      (fun q => ∑ t, cartesianPartial i (v t) q) Ω := by
  intro x hx
  simp only [cartesianPartial,fderiv_sum (u := Finset.univ)
    (fun t _ => ((hv t).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)),
    ContinuousLinearMap.sum_apply]

private theorem derivative_sum (v : CartesianTerm → Scalar) (hv : ∀ t, ContDiffOn ℝ ∞ (v t) Ω)
    (w : CartesianTerm) : EqOn (derivative w (fun q => ∑ t, v t q))
      (fun q => ∑ t, derivative w (v t) q) Ω := by
  cases w with
  | value => exact fun _ _ => rfl
  | first i => exact partial_sum op v hv i
  | second i j =>
    exact (partial_congr op (partial_sum op v hv j) i).trans
      (partial_sum op _ (fun t => smooth_partial op (hv t) j) i)

private theorem composition (a b : Coefficients) {f : Scalar} (hf : ContDiffOn ℝ ∞ f Ω)
    (hb : ∀ w, ContDiffOn ℝ ∞ (b w) Ω) (x : V) (hx : x ∈ Ω) :
    scalarOperator a (scalarOperator b f) x =
      ∑ i, ∑ k, a i x * (coefficientTerms i (b k) (derivative k f) x +
        b k x * derivative i (derivative k f) x) := by
  unfold scalarOperator
  apply sum_congr rfl
  intro i _
  rw [derivative_sum op _ (fun k => (hb k).mul (smooth_derivative op hf k)) i hx,mul_sum]
  apply sum_congr rfl
  intro k _
  exact congrArg (a i x * ·) (derivative_mul op (hb k) (smooth_derivative op hf k) i hx)

/-- Exact commutator of arbitrary smooth scalar operators of order at most
two in the actual three-dimensional Cartesian coordinates. Every surviving
term has at least one differentiated coefficient and at most three derivatives
on f, as made explicit by coefficientTerms. -/
theorem commutator_leibniz (a b : Coefficients) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) Ω) {f : Scalar} (hf : ContDiffOn ℝ ∞ f Ω) (x : V) (hx : x∈Ω) :
    scalarOperator a (scalarOperator b f) x - scalarOperator b (scalarOperator a f) x =
      ∑ i, ∑ k, (a i x * coefficientTerms i (b k) (derivative k f) x -
        b k x * coefficientTerms k (a i) (derivative i f) x) := by
  rw [composition op a b hf hb x hx,composition op b a hf ha x hx]
  rw [Finset.sum_comm (f := fun i k => b i x *
    (coefficientTerms i (a k) (derivative k f) x + a k x * derivative i (derivative k f) x))]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [cartesian_derivatives_commute op hf i k hx]
  ring

/-- The two ordered pairs in a fourth Cartesian derivative may be exchanged. -/
theorem cartesian_fourth_partials_commute {f : Scalar} (hf : ContDiffOn ℝ ∞ f Ω)
    (i j k l : Fin 3) :
    EqOn (cartesianPartial i (cartesianPartial j (cartesianPartial k (cartesianPartial l f))))
      (cartesianPartial k (cartesianPartial l (cartesianPartial i (cartesianPartial j f)))) Ω :=
  cartesian_derivatives_commute op hf (.second i j) (.second k l)

/-- Agreement through third order at a single point implies agreement of the
commutators at that point, even for variable coefficients. -/
theorem commutator_of_equal_third_jets (a b : Coefficients) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) Ω)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) Ω) {f g : Scalar} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) (x : V) (hx : x ∈ Ω)
    (same : ∀ t, derivative t f x = derivative t g x)
    (third : ∀ i t, cartesianPartial i (derivative t f) x = cartesianPartial i (derivative t g) x) :
    scalarOperator a (scalarOperator b f) x - scalarOperator b (scalarOperator a f) x =
    scalarOperator a (scalarOperator b g) x - scalarOperator b (scalarOperator a g) x := by
  have hcoeff (t w : CartesianTerm) (c : Scalar) :
      coefficientTerms t c (derivative w f) x = coefficientTerms t c (derivative w g) x := by
    cases t <;> simp only [coefficientTerms, same, third]
  rw [commutator_leibniz op a b ha hb hf x hx, commutator_leibniz op a b ha hb hg x hx]
  simp only [hcoeff]

private theorem operator_congr (a : Coefficients) {f g : Scalar} (h : EqOn f g Ω) :
    EqOn (scalarOperator a f) (scalarOperator a g) Ω := by
  intro x hx
  unfold scalarOperator
  apply sum_congr rfl
  intro t _
  apply congrArg (a t x * ·)
  cases t with
  | value => exact h hx
  | first i => exact partial_congr op h i hx
  | second i j => exact partial_congr op (partial_congr op h j) i hx

private theorem operator_add (a : Coefficients) {f g : Scalar} (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) :
    EqOn (scalarOperator a (fun q => f q + g q)) (fun q => scalarOperator a f q + scalarOperator a g q) Ω := by
  intro x hx
  unfold scalarOperator
  dsimp only
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [← mul_add]
  apply congrArg (a t x * ·)
  cases t with
  | value => rfl
  | first i => exact partial_add op hf hg i hx
  | second i j =>
    exact (partial_congr op (partial_add op hf hg j) i).trans
      (partial_add op (smooth_partial op hf j) (smooth_partial op hg j) i) hx

/-- If p = Qs + m and Ls = n on an open set, apply L to the first equation
and commute L through Q. In the T1 application, p is one component of ΔU,
s is 2 B·U, and n,m are the lower order parts of the second order system. -/
theorem elimination_of_two_scalar_equations (a b : Coefficients)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) Ω) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) Ω)
    {p s m n : Scalar} (hs : ContDiffOn ℝ ∞ s Ω) (hm : ContDiffOn ℝ ∞ m Ω)
    (hp : EqOn p (fun q => scalarOperator b s q + m q) Ω)
    (hn : EqOn (scalarOperator a s) n Ω) (x : V) (hx : x ∈ Ω) :
    scalarOperator a p x = scalarOperator b n x + scalarOperator a m x +
      ∑ i, ∑ k, (a i x * coefficientTerms i (b k) (derivative k s) x -
        b k x * coefficientTerms k (a i) (derivative i s) x) := by
  have hbs : ContDiffOn ℝ ∞ (scalarOperator b s) Ω :=
    ContDiffOn.sum (fun t _ => (hb t).mul (smooth_derivative op hs t))
  have split := operator_add op a hbs hm hx
  have comm := commutator_leibniz op a b ha hb hs x hx
  rw [operator_congr op a hp hx, split]
  dsimp only
  rw [← operator_congr op b hn hx, ← comm]
  ring

end
#print axioms cartesian_derivatives_commute
#print axioms cartesian_fourth_partials_commute
#print axioms commutator_leibniz
#print axioms commutator_of_equal_third_jets
#print axioms elimination_of_two_scalar_equations
end QSR.TokamakScalarCommutator
