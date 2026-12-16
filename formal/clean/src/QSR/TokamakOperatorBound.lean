import QSR.TokamakScalarCommutator

/-! Local estimates on the actual Cartesian fourth-order elimination. -/
noncomputable section
namespace QSR.TokamakOperatorBound
open QSR.Target QSR.LocalJet QSR.TokamakScalarCommutator Set Finset Filter
open scoped ContDiff Topology

/-- All ordered Cartesian derivatives up to the indicated order, each once. -/
def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Unit ⊕ (Fin 3 × Word n)

instance (n : ℕ) : Fintype (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype (Unit ⊕ (Fin 3 × Word n)))

def wordDerivative : (n : ℕ) → Word n → Scalar → Scalar
  | 0, _, f => f
  | _+1, .inl _, f => f
  | n+1, .inr (i,w), f => cartesianPartial i (wordDerivative n w f)

def raiseWord : (n : ℕ) → Word n → Word (n+1)
  | 0, _ => .inl ()
  | _+1, .inl _ => .inl ()
  | n+1, .inr (i,w) => .inr (i,raiseWord n w)

private theorem raiseWord_eq (n : ℕ) (w : Word n) (f : Scalar) :
    wordDerivative (n+1) (raiseWord n w) f = wordDerivative n w f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨⟩ | ⟨i,w⟩
    · rfl
    · exact congrArg (cartesianPartial i) (ih w)

abbrev Input (m : ℕ) := Fin m → Scalar
abbrev Expression (m : ℕ) := Input m → Scalar
def SmoothInput {m : ℕ} (Ω : Set V) (u : Input m) := ∀ k, ContDiffOn ℝ ∞ (u k) Ω

def jetMass {m : ℕ} (n : ℕ) (u : Input m) (x : V) : ℝ :=
  ∑ k, ∑ w : Word n, |wordDerivative n w (u k) x|

private theorem mass_nonneg {m : ℕ} (n : ℕ) (u : Input m) (x : V) : 0 ≤ jetMass n u x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem term_le_mass {m : ℕ} (n : ℕ) (k : Fin m) (w : Word n) (u : Input m) (x : V) :
    |wordDerivative n w (u k) x| ≤ jetMass n u x := by
  exact (Finset.single_le_sum (f := fun v : Word n => |wordDerivative n v (u k) x|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ w)).trans
    (Finset.single_le_sum (f := fun i : Fin m => ∑ v : Word n, |wordDerivative n v (u i) x|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))

/-- Finite smooth-coefficient linear expressions in the ordered jets of the
unknown. The equality rule changes the representing expression only on Ω. -/
inductive Form {m : ℕ} (Ω : Set V) (n : ℕ) : Expression m → Prop where
  | atom (k : Fin m) (w : Word n) : Form Ω n (fun u => wordDerivative n w (u k))
  | zero : Form Ω n (fun _ _ => 0)
  | add {F G} : Form Ω n F → Form Ω n G → Form Ω n (fun u x => F u x + G u x)
  | scale (c : Scalar) (hc : ContDiffOn ℝ ∞ c Ω) {F} : Form Ω n F →
      Form Ω n (fun u x => c x * F u x)
  | agree {F G} : Form Ω n F → (∀ u, SmoothInput Ω u → EqOn (G u) (F u) Ω) → Form Ω n G

section
variable {Ω : Set V} (op : IsOpen Ω) {m n : ℕ} {F G : Expression m}
include op

private theorem smoothD {f : Scalar} (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin 3) :
    ContDiffOn ℝ ∞ (cartesianPartial i f) Ω := by
  intro x hx
  exact (((hf.contDiffAt (op.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

private theorem wordSmooth {f : Scalar} (hf : ContDiffOn ℝ ∞ f Ω) (n : ℕ) (w : Word n) :
    ContDiffOn ℝ ∞ (wordDerivative n w f) Ω := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rcases w with ⟨⟩ | ⟨i,w⟩
    · exact hf
    · exact smoothD op (ih w) i

theorem Form.smooth (h : Form Ω n F) (u : Input m) (hu : SmoothInput Ω u) : ContDiffOn ℝ ∞ (F u) Ω := by
  induction h with
  | atom k w => exact wordSmooth op (hu k) n w
  | zero => exact contDiffOn_const
  | add _ _ ih jh => exact ih.add jh
  | scale _ hc _ ih => exact hc.mul ih
  | agree _ h ih => exact ih.congr (h u hu)

omit op in
theorem Form.raise (h : Form Ω n F) : Form Ω (n+1) F := by
  induction h with
  | atom k w =>
    exact (Form.atom (n := n+1) k (raiseWord n w)).agree fun u _ _ _ =>
      congrFun (raiseWord_eq n w (u k)).symm _
  | zero => exact .zero
  | add _ _ ih jh => exact ih.add jh
  | scale c hc _ ih => exact .scale c hc ih
  | agree _ eq ih => exact ih.agree eq

private theorem partialCongr {f g : Scalar} (eq : EqOn f g Ω) (i : Fin 3) :
    EqOn (cartesianPartial i f) (cartesianPartial i g) Ω := fun _ hx =>
  DFunLike.congr_fun ((eq.eventuallyEq_of_mem (op.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)) _

theorem Form.differentiate (h : Form Ω n F) (i : Fin 3) :
    Form Ω (n+1) (fun u => cartesianPartial i (F u)) := by
  induction h with
  | atom k w => exact Form.atom (n := n+1) k (Sum.inr (i,w))
  | zero =>
    exact Form.zero.agree fun _ _ x _ => by simp [cartesianPartial]
  | add hF hG ih jh =>
    apply (ih.add jh).agree
    intro u hu x hx
    simp only [cartesianPartial, fderiv_add (((hF.smooth op u hu).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
      (((hG.smooth op u hu).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)), ContinuousLinearMap.add_apply]
  | scale c hc hF ih =>
    apply ((Form.scale (cartesianPartial i c) (smoothD op hc i) hF.raise).add (Form.scale c hc ih)).agree
    intro u hu x hx
    simp only [cartesianPartial, fderiv_mul ((hc.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
      (((hF.smooth op u hu).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)),
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  | agree _ eq ih => exact ih.agree fun u hu => partialCongr op (eq u hu) i

omit op in
theorem Form.finSum {ι : Type} (s : Finset ι) (f : ι → Expression m) (h : ∀ i∈s, Form Ω n (f i)) :
    Form Ω n (fun u x => ∑ i∈s, f i u x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Form.zero.agree fun _ _ _ _ => by simp
  | @insert i s hi ih =>
    exact ((h i (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))).agree
      fun _ _ _ _ => by rw [sum_insert hi]

omit op in
private theorem Form.sub (h : Form Ω n F) (g : Form Ω n G) : Form Ω n (fun u x => F u x - G u x) :=
  (h.add (Form.scale (fun _ => -1) contDiffOn_const g)).agree fun _ _ _ _ => by simp [sub_eq_add_neg]

omit op in
theorem Form.majorant (h : Form Ω n F) : ∃ c : Scalar, ContinuousOn c Ω ∧
    ∀ u, SmoothInput Ω u → ∀ x ∈ Ω, |F u x| ≤ c x * jetMass n u x := by
  induction h with
  | atom k w =>
    exact ⟨fun _ => 1, continuousOn_const, fun u _ x _ => by simpa using term_le_mass n k w u x⟩
  | zero =>
    exact ⟨fun _ => 0, continuousOn_const, fun _ _ _ _ => by simp⟩
  | add _ _ ih jh =>
    obtain ⟨a, ca, ha⟩ := ih
    obtain ⟨b, cb, hb⟩ := jh
    exact ⟨fun x => a x+b x, ca.add cb, fun u hu x hx =>
      (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (ha u hu x hx) (hb u hu x hx))⟩
  | scale c hc _ ih =>
    obtain ⟨a, ca, ha⟩ := ih
    exact ⟨fun x => |c x| * a x, hc.continuousOn.abs.mul ca, fun u hu x hx =>
      by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (ha u hu x hx) (abs_nonneg _)⟩
  | agree _ eq ih =>
    obtain ⟨a, ca, ha⟩ := ih
    exact ⟨a, ca, fun u hu x hx => by rw [eq u hu hx]; exact ha u hu x hx⟩

theorem family_local_bound {ι : Type} [Fintype ι] (P : ι → Expression m) (hp : ∀ i, Form Ω n (P i))
    (x : V) (hx : x ∈ Ω) : ∃ C > 0, ∀ᶠ y in 𝓝 x, y ∈ Ω ∧
      ∀ i u, SmoothInput Ω u → |P i u y| ≤ C * jetMass n u y := by
  classical
  choose c hc hb using fun i => (hp i).majorant
  let b : Scalar := fun y => ∑ i, |c i y|
  have cb : ContinuousOn b Ω := continuousOn_finset_sum _ fun i _ => (hc i).abs
  have bn : 0 ≤ b x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨b x+1, by linarith, ?_⟩
  have close := (cb.continuousAt (op.mem_nhds hx)).eventually_lt
    (g := fun _ => b x + 1) continuousAt_const (by simp)
  filter_upwards [op.mem_nhds hx, close] with y hy hbound
  refine ⟨hy, fun i u hu => (hb i u hu y hy).trans (mul_le_mul_of_nonneg_right ?_ (mass_nonneg n u y))⟩
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |c j y|) (fun _ _ => abs_nonneg _)
    (mem_univ i)).trans hbound.le)

end

/-- A general scalar lower-order observation of a vector input. -/
structure FirstOrderData (m : ℕ) where
  value : Fin m → Scalar
  first : Fin m → Fin 3 → Scalar

def FirstOrderData.smooth {m : ℕ} (a : FirstOrderData m) (Ω : Set V) : Prop :=
  (∀ k, ContDiffOn ℝ ∞ (a.value k) Ω) ∧ (∀ k i, ContDiffOn ℝ ∞ (a.first k i) Ω)

def valueObservation {m : ℕ} (a : Fin m → Scalar) : Expression m := fun u x => ∑ k, a k x * u k x

def FirstOrderData.apply {m : ℕ} (a : FirstOrderData m) : Expression m := fun u x =>
  valueObservation a.value u x + ∑ k, ∑ i, a.first k i x * cartesianPartial i (u k) x

private theorem value_form {m : ℕ} {Ω : Set V} (a : Fin m → Scalar) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) Ω) :
    Form Ω 0 (valueObservation a) :=
  Form.finSum _ _ fun k _ => Form.scale (a k) (ha k) (Form.atom (n := 0) k ())

theorem first_order_form {m : ℕ} {Ω : Set V} (a : FirstOrderData m) (ha : a.smooth Ω) :
    Form Ω 1 a.apply := by
  apply (value_form a.value ha.1).raise.add
  apply Form.finSum
  intro k _
  apply Form.finSum
  intro i _
  exact Form.scale (a.first k i) (ha.2 k i) (Form.atom (n := 1) k (.inr (i,())))

section
variable {m n : ℕ} {Ω : Set V} (op : IsOpen Ω) {F : Expression m}
include op

private theorem derivative_form (h : Form Ω n F) (t : CartesianTerm) :
    Form Ω (n+2) (fun u => derivative t (F u)) := by
  cases t with
  | value => exact h.raise.raise
  | first i => exact (h.differentiate op i).raise
  | second i j => exact (h.differentiate op j).differentiate op i

theorem scalar_operator_form (h : Form Ω n F) (a : Coefficients) (ha : ∀ t, ContDiffOn ℝ ∞ (a t) Ω) :
    Form Ω (n+2) (fun u => scalarOperator a (F u)) :=
  Form.finSum _ _ fun t _ => Form.scale (a t) (ha t) (derivative_form op h t)

private theorem coefficient_form (h : Form Ω n F) (t : CartesianTerm) (c : Scalar) (hc : ContDiffOn ℝ ∞ c Ω) :
    Form Ω (n+1) (fun u => coefficientTerms t c (F u)) := by
  cases t with
  | value => exact Form.zero
  | first i => exact Form.scale _ (smoothD op hc i) h.raise
  | second i j =>
    exact (((Form.scale _ (smoothD op (smoothD op hc j) i) h.raise).add
      (Form.scale _ (smoothD op hc j) (h.differentiate op i))).add
      (Form.scale _ (smoothD op hc i) (h.differentiate op j)))

theorem commutator_form (h : Form Ω n F) (a b : Coefficients)
    (ha : ∀ t, ContDiffOn ℝ ∞ (a t) Ω) (hb : ∀ t, ContDiffOn ℝ ∞ (b t) Ω) :
    Form Ω (n+3) (fun u x => scalarOperator a (scalarOperator b (F u)) x -
      scalarOperator b (scalarOperator a (F u)) x) := by
  apply Form.agree (F := fun u x => ∑ i, ∑ k, (a i x * coefficientTerms i (b k) (derivative k (F u)) x -
    b k x * coefficientTerms k (a i) (derivative i (F u)) x))
  · apply Form.finSum
    intro i _
    apply Form.finSum
    intro k _
    exact (Form.scale _ (ha i) (coefficient_form op (derivative_form op h k) i _ (hb k))).sub
      (Form.scale _ (hb k) (coefficient_form op (derivative_form op h i) k _ (ha i)))
  · intro u hu x hx
    exact commutator_leibniz op a b ha hb (h.smooth op u hu) x hx

end

/-- The unexpanded physical scalar right side Q_i N₁u + [L,Q_i](b·u) + L M₁ᵢu. -/
def fourthOrderRhs {m : ℕ} (L Q : Coefficients) (b : Fin m → Scalar) (N M : FirstOrderData m) :
    Expression m := fun u x =>
  scalarOperator Q (N.apply u) x +
    (scalarOperator L (scalarOperator Q (valueObservation b u)) x -
    scalarOperator Q (scalarOperator L (valueObservation b u)) x) +
    scalarOperator L (M.apply u) x

theorem fourth_order_rhs_form {m : ℕ} {Ω : Set V} (op : IsOpen Ω) (L Q : Coefficients)
    (b : Fin m → Scalar) (N M : FirstOrderData m) (hL : ∀ t, ContDiffOn ℝ ∞ (L t) Ω)
    (hQ : ∀ t, ContDiffOn ℝ ∞ (Q t) Ω) (hb : ∀ k, ContDiffOn ℝ ∞ (b k) Ω)
    (hN : N.smooth Ω) (hM : M.smooth Ω) :
    Form Ω 3 (fourthOrderRhs L Q b N M) :=
  ((scalar_operator_form op (first_order_form N hN) Q hQ).add
    (commutator_form op (value_form b hb) L Q hL hQ)).add
    (scalar_operator_form op (first_order_form M hM) L hL)

/-- One neighborhood and one positive constant for every component, uniform
also over all smooth input fields. The finite sum has the 1+3+9+27 distinct
ordered coordinate derivatives per component through degree three. -/
theorem fourth_order_rhs_local_bound {m : ℕ} {ι : Type} [Fintype ι] {Ω : Set V} (op : IsOpen Ω)
    (L : Coefficients) (Q : ι → Coefficients) (b : Fin m → Scalar) (N : FirstOrderData m)
    (M : ι → FirstOrderData m) (hL : ∀ t, ContDiffOn ℝ ∞ (L t) Ω)
    (hQ : ∀ i t, ContDiffOn ℝ ∞ (Q i t) Ω) (hb : ∀ k, ContDiffOn ℝ ∞ (b k) Ω)
    (hN : N.smooth Ω) (hM : ∀ i, (M i).smooth Ω) (x : V) (hx : x ∈ Ω) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ ∀ i u, SmoothInput Ω u →
      |fourthOrderRhs L (Q i) b N (M i) u y| ≤ C * jetMass 3 u y :=
  family_local_bound op _ (fun i => fourth_order_rhs_form op L (Q i) b N (M i) hL (hQ i) hb hN (hM i)) x hx

/-- The constant Jacobian matrix that maps the i-th input coordinate to the k-th output. -/
def cartesianMatrixUnit (k i : Fin 3) : V →L[ℝ] V :=
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).smulRight (basisVec k)

private theorem cartesianVector_basis (v : V) : (∑ k, v k • basisVec k) = v := by
  ext j
  simp [basisVec, Finset.sum_apply, Pi.single_apply]

private theorem cartesianJacobian_basis (d : V →L[ℝ] V) :
    (∑ k, ∑ i, (d (basisVec i) k) • cartesianMatrixUnit k i) = d := by
  ext v j
  have eq := congrArg (fun z : V => d z j) (cartesianVector_basis v)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at eq
  rw [← eq, Finset.sum_comm]
  simp [cartesianMatrixUnit, basisVec, ContinuousLinearMap.sum_apply, Finset.sum_apply, Pi.single_apply, mul_comm]

abbrev PhysicalFirstJet := V × (V →L[ℝ] V)
abbrev FirstFunctional := PhysicalFirstJet →L[ℝ] ℝ

/-- Coefficients obtained by evaluating the functional on Cartesian vector
basis elements and elementary Jacobian matrices. -/
def cartesianFirstCoefficients (A : V → FirstFunctional) : FirstOrderData 3 where
  value := fun k x => A x (basisVec k, 0)
  first := fun k i x => A x (0, cartesianMatrixUnit k i)

theorem cartesianFirstCoefficients_smooth {Ω : Set V} (A : V → FirstFunctional)
    (hA : ContDiffOn ℝ ∞ A Ω) : (cartesianFirstCoefficients A).smooth Ω :=
  ⟨fun _ => hA.clm_apply contDiffOn_const, fun _ _ => hA.clm_apply contDiffOn_const⟩

theorem cartesian_first_jet_basis (A : FirstFunctional) (v : V) (d : V →L[ℝ] V) :
    A (v,d) = (∑ k, A (basisVec k,0) * v k) +
      ∑ k, ∑ i, A (0,cartesianMatrixUnit k i) * d (basisVec i) k := by
  have val := congrArg (A.comp (ContinuousLinearMap.inl ℝ V (V →L[ℝ] V))) (cartesianVector_basis v)
  have jac := congrArg (A.comp (ContinuousLinearMap.inr ℝ V (V →L[ℝ] V))) (cartesianJacobian_basis d)
  simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, smul_eq_mul] at val jac
  rw [show (v,d) = (v,0) + (0,d) by simp, map_add, ← val, ← jac]
  simp [mul_comm]

theorem cartesian_first_coefficients_apply (A : V → FirstFunctional) (U : Field) (x : V)
    (hU : DifferentiableAt ℝ U x) :
    (cartesianFirstCoefficients A).apply (fun k y => U y k) x = A x (U x, fderiv ℝ U x) := by
  rw [cartesian_first_jet_basis]
  have df (i k : Fin 3) : cartesianPartial i (fun y => U y k) x = fderiv ℝ U x (basisVec i) k :=
    DFunLike.congr_fun (((ContinuousLinearMap.proj k : V →L[ℝ] ℝ).hasFDerivAt.comp x hU.hasFDerivAt).fderiv) _
  simp only [FirstOrderData.apply, valueObservation, cartesianFirstCoefficients,df]

/-- The second order physical equations imply the common fourth order
estimate. Its constant and neighborhood are chosen before the solution. -/
theorem common_fourth_order_bound_of_equations {m : ℕ} {ι : Type} [Fintype ι] {Ω : Set V}
    (op : IsOpen Ω) (L : Coefficients) (Q : ι → Coefficients) (b : Fin m → Scalar)
    (N : FirstOrderData m) (M : ι → FirstOrderData m) (hL : ∀ t, ContDiffOn ℝ ∞ (L t) Ω)
    (hQ : ∀ i t, ContDiffOn ℝ ∞ (Q i t) Ω) (hb : ∀ k, ContDiffOn ℝ ∞ (b k) Ω)
    (hN : N.smooth Ω) (hM : ∀ i, (M i).smooth Ω) (x : V) (hx : x ∈ Ω) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ ∀ (u : Input m) (p : ι → Scalar), SmoothInput Ω u →
      (∀ i, EqOn (p i) (fun z => scalarOperator (Q i) (valueObservation b u) z + (M i).apply u z) Ω) →
      EqOn (scalarOperator L (valueObservation b u)) (N.apply u) Ω →
      ∀ i, |scalarOperator L (p i) y| ≤ C * jetMass 3 u y := by
  obtain ⟨C, pos, h⟩ := fourth_order_rhs_local_bound op L Q b N M hL hQ hb hN hM x hx
  refine ⟨C, pos, ?_⟩
  filter_upwards [h] with y hy
  refine ⟨hy.1, ?_⟩
  intro u p hu hp hn i
  have hs := (value_form b hb).smooth op u hu
  have hm := (first_order_form (M i) (hM i)).smooth op u hu
  have eq := elimination_of_two_scalar_equations op L (Q i) hL (hQ i) hs hm (hp i) hn y hy.1
  have comm := commutator_leibniz op L (Q i) hL (hQ i) hs y hy.1
  rw [← comm] at eq
  exact (show scalarOperator L (p i) y = fourthOrderRhs L (Q i) b N (M i) u y by
    rw [eq]; unfold fourthOrderRhs; ring) ▸ hy.2 i u hu

#print axioms common_fourth_order_bound_of_equations
#print axioms fourth_order_rhs_local_bound
#print axioms fourth_order_rhs_form
#print axioms cartesian_first_jet_basis
#print axioms cartesian_first_coefficients_apply
#print axioms cartesianFirstCoefficients_smooth
end QSR.TokamakOperatorBound
