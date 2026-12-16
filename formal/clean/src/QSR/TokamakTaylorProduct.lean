import QSR.TokamakTaylorDifferentiation
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum

/-! Product coefficients of physical transverse Taylor jets on an open chart. -/
noncomputable section
namespace QSR.TokamakTaylor
open Finset Function Set
open scoped ContDiff Topology

section
variable {U : Set Cyl} (hu : IsOpen U)
include hu

omit hu in
private theorem divide_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ) (a : ℝ) :
    (∑ i ∈ s, F i)/a = ∑ i ∈ s, F i/a := by simp only [div_eq_mul_inv, sum_mul]

private theorem dir_sum {ι : Type*} (s : Finset ι) (F : ι → Cyl → ℝ)
    (h : ∀ i ∈ s, ContDiffOn ℝ ∞ (F i) U) (v : Cyl) :
    EqOn (dir v (fun x => ∑ i ∈ s, F i x)) (fun x => ∑ i ∈ s, dir v (F i) x) U := by
  intro x hx
  have d := (HasFDerivAt.sum (u := s) fun i hi =>
    ((h i hi).contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => ∑ i ∈ s, F i x) x v = _
  rw [d]
  simp [dir,ContinuousLinearMap.sum_apply]

private theorem dir_cmul {f : Cyl → ℝ} (h : ContDiffOn ℝ ∞ f U) (v : Cyl) (a : ℝ) :
    EqOn (dir v (fun x => a*f x)) (fun x => a*dir v f x) U := by
  intro x hx
  simp [dir,fderiv_const_mul ((h.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp))]

private theorem iter_sum {ι : Type*} (S : Finset ι) (F : ι → Cyl → ℝ)
    (h : ∀ i ∈ S, ContDiffOn ℝ ∞ (F i) U) (v : Cyl) (n : ℕ) :
    EqOn ((dir v)^[n] (fun x => ∑ i ∈ S, F i x)) (fun x => ∑ i ∈ S, (dir v)^[n] (F i) x) U := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact (iter_dir_congr hu ih v 1).trans (dir_sum hu S _ (fun i hi => smooth_iter hu (h i hi) v n) v)

private theorem iter_cmul {f : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U) (a : ℝ) (v : Cyl) (n : ℕ) :
    EqOn ((dir v)^[n] (fun x => a*f x)) (fun x => a*((dir v)^[n] f x)) U := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact (iter_dir_congr hu ih v 1).trans (dir_cmul hu (smooth_iter hu hf v n) v a)

private theorem directional_leibniz {f g : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (v : Cyl) (n : ℕ) :
    EqOn ((dir v)^[n] (fun x => f x*g x))
      (fun x => ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ)*
        (((dir v)^[ij.1] f x)*((dir v)^[ij.2] g x))) U := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have move := iter_dir_congr hu ih v 1 hx
    simp only [iterate_one] at move
    rw [iterate_succ_apply', move]
    dsimp only
    rw [dir_sum hu _ _ (fun ij _ => contDiffOn_const.mul
      ((smooth_iter hu hf v ij.1).mul (smooth_iter hu hg v ij.2))) v hx]
    rw [sum_antidiagonal_choose_succ_mul (fun a b => ((dir v)^[a] f x)*((dir v)^[b] g x)) n,
      ← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have fi := (smooth_iter hu hf v i).contDiffAt (hu.mem_nhds hx)
    have gj := (smooth_iter hu hg v j).contDiffAt (hu.mem_nhds hx)
    have choose := n.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm
    simp only [dir, fderiv_const_mul ((fi.mul gj).differentiableAt (by simp)),
      fderiv_mul (fi.differentiableAt (by simp)) (gj.differentiableAt (by simp)),
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
      iterate_succ_apply'] 
    change _ = _ * (_ * dir v ((dir v)^[j] g) x) + _ * (dir v ((dir v)^[i] f) x * _)
    rw [choose]
    unfold dir
    ring

/-- Bivariate Cauchy product for the ordinary two-variable coefficients
of the original fields at a single interior axis mark. -/
theorem coefficient_mul {f g : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {φ : ℝ} (hm : (φ,(0,0)) ∈ U) (i j : ℕ) :
    coefficient (fun x => f x*g x) φ i j =
      ∑ yz ∈ antidiagonal j, ∑ xx ∈ antidiagonal i,
        coefficient f φ xx.1 yz.1 * coefficient g φ xx.2 yz.2 := by
  have h := iter_dir_congr hu (directional_leibniz hu hf hg ey j) ex i hm
  have smooth (k : ℕ × ℕ) : ContDiffOn ℝ ∞
      (fun p => ((dir ey)^[k.1] f p) * ((dir ey)^[k.2] g p)) U :=
    (smooth_iter hu hf ey k.1).mul (smooth_iter hu hg ey k.2)
  unfold coefficient
  rw [h, iter_sum hu _ _ (fun k _ => contDiffOn_const.mul (smooth k)) ex i hm]
  simp only [divide_sum]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  rw [iter_cmul hu (smooth (a,b)) (j.choose a : ℝ) ex i hm]
  dsimp only
  rw [directional_leibniz hu (smooth_iter hu hf ey a) (smooth_iter hu hg ey b) ex i hm,
    mul_sum, divide_sum, divide_sum]
  apply sum_congr rfl
  rintro ⟨c,d⟩ hcd
  have e1 : a+b=j := mem_antidiagonal.mp hab
  have e2 : c+d=i := mem_antidiagonal.mp hcd
  simp only [← e1, ← e2, Nat.cast_add_choose]
  field_simp
  ring

/-- If the factors vanish below transverse orders m and n, their product
vanishes below order m+n, with no analyticity assumption. -/
theorem coefficient_mul_zero_lt {f g : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {φ : ℝ} (hm : (φ,(0,0)) ∈ U) {m n : ℕ}
    (zf : ∀ a b, a+b<m → coefficient f φ a b = 0)
    (zg : ∀ a b, a+b<n → coefficient g φ a b = 0)
    (i j : ℕ) (hlt : i+j<m+n) : coefficient (fun x => f x*g x) φ i j = 0 := by
  rw [coefficient_mul hu hf hg hm]
  apply sum_eq_zero
  rintro ⟨a,b⟩ hab
  apply sum_eq_zero
  rintro ⟨c,d⟩ hcd
  have h1 : a+b=j := mem_antidiagonal.mp hab
  have h2 : c+d=i := mem_antidiagonal.mp hcd
  rcases (show c+a<m ∨ d+b<n by omega) with h|h
  · simp [zf c a h]
  · simp [zg d b h]

omit hu in
theorem coefficient_zero_of_term_zero {f : Cyl → ℝ} {φ : ℝ} (i j : ℕ)
    (hz : transverseTerm (i+j) f φ = 0) : coefficient f φ i j = 0 := by
  let n := i+j
  let p : Polynomial ℝ := ∑ k ∈ range (n+1), Polynomial.C (coefficient f φ k (n-k)) * Polynomial.X^k
  have zero_poly : p = 0 := by
    apply Polynomial.funext
    intro x
    have h := congrFun hz (x,1)
    simpa [p, transverseTerm, Polynomial.eval_finset_sum,n] using h
  have hi : i ∈ range (n+1) := by simp [n]; omega
  simpa [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, hi, n]
    using congrArg (fun q : Polynomial ℝ => q.coeff i) zero_poly

/-- Multiplication adds the transverse vanishing orders of the homogeneous fields
at any interior axis mark. -/
theorem transverseTerm_mul_zero_lt {f g : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {φ : ℝ} (hm : (φ,(0,0)) ∈ U) {m n : ℕ}
    (zf : ∀ j<m, transverseTerm j f φ = 0) (zg : ∀ j<n, transverseTerm j g φ = 0)
    (j : ℕ) (hj : j<m+n) : transverseTerm j (fun x => f x*g x) φ = 0 := by
  funext p
  change (∑ i ∈ range (j+1), _) = 0
  apply sum_eq_zero
  intro i hi
  have h := mem_range.mp hi
  rw [coefficient_mul_zero_lt hu hf hg hm
    (fun a b ha => coefficient_zero_of_term_zero a b (zf _ ha))
    (fun a b ha => coefficient_zero_of_term_zero a b (zg _ ha)) i (j-i) (by omega)]
  simp

omit hu in
private theorem flatten (s : Finset (ℕ × ℕ)) (t w : ℕ × ℕ → Finset (ℕ × ℕ))
    (F : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) :
    (∑ z ∈ s, ∑ a ∈ t z, ∑ b ∈ w z, F a b) =
      ∑ z ∈ s.sigma (fun ij => t ij ×ˢ w ij), F z.2.1 z.2.2 := by
  rw [sum_sigma]
  exact sum_congr rfl (fun z _ => (sum_product' (t z) (w z) F).symm)

omit hu in
private theorem regroup (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ ij ∈ antidiagonal n, ∑ ab ∈ antidiagonal ij.2, ∑ cd ∈ antidiagonal ij.1,
      F cd.1 ab.1 cd.2 ab.2) =
    ∑ uv ∈ antidiagonal n, ∑ ca ∈ antidiagonal uv.1, ∑ db ∈ antidiagonal uv.2,
      F ca.1 ca.2 db.1 db.2 := by
  rw [flatten, flatten]
  refine sum_bij'
    (fun ⟨_, (a,b), (c,d)⟩ _ => ⟨(c+a,d+b), (c,a), (d,b)⟩)
    (fun ⟨_, (c,a), (d,b)⟩ _ => ⟨(c+d,a+b), (a,b), (c,d)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,j⟩, ⟨a,b⟩, ⟨c,d⟩⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal] at h ⊢
    rcases h with ⟨h1,h2,h3⟩
    exact ⟨by omega,trivial,trivial⟩
  · rintro ⟨⟨u,v⟩, ⟨c,a⟩, ⟨d,b⟩⟩ h
    simp only [mem_sigma, mem_product, mem_antidiagonal] at h ⊢
    rcases h with ⟨h1,h2,h3⟩
    exact ⟨by omega,trivial,trivial⟩
  · rintro ⟨⟨i,j⟩, ⟨a,b⟩, ⟨c,d⟩⟩ h
    obtain ⟨_,hb,hd⟩ := (by simpa only [mem_sigma,mem_product,mem_antidiagonal] using h :
      i+j=n ∧ a+b=j ∧ c+d=i)
    simp [hb,hd]
  · rintro ⟨⟨u,v⟩, ⟨c,a⟩, ⟨d,b⟩⟩ h
    obtain ⟨_,ha,hb⟩ := (by simpa only [mem_sigma,mem_product,mem_antidiagonal] using h :
      u+v=n ∧ c+a=u ∧ d+b=v)
    simp [ha,hb]
  · rintro ⟨_, ⟨a,b⟩, ⟨c,d⟩⟩ _
    rfl

omit hu in
private theorem transverse_antidiagonal (j : ℕ) (f : Cyl → ℝ) (φ : ℝ) (p : ℝ × ℝ) :
    transverseTerm j f φ p =
      ∑ ij ∈ antidiagonal j, coefficient f φ ij.1 ij.2 * p.1^ij.1 * p.2^ij.2 :=
  (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => coefficient f φ i k * p.1^i * p.2^k) j).symm

/-- For ordinary homogeneous Taylor polynomials the degree-j layer of fg is
the sum of all products of layers of complementary degree. -/
theorem transverseTerm_mul {f g : Cyl → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) {φ : ℝ} (hm : (φ,(0,0)) ∈ U) (j : ℕ) (p : ℝ × ℝ) :
    transverseTerm j (fun x => f x*g x) φ p =
      ∑ i ∈ range (j+1), transverseTerm i f φ p * transverseTerm (j-i) g φ p := by
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => transverseTerm a f φ p * transverseTerm b g φ p) j]
  simp only [transverse_antidiagonal, coefficient_mul hu hf hg hm, sum_mul, mul_sum]
  let F := fun (c a d b : ℕ) =>
    (coefficient f φ c a * p.1^c * p.2^a) * (coefficient g φ d b * p.1^d * p.2^b)
  calc
    _ = ∑ ij ∈ antidiagonal j, ∑ ab ∈ antidiagonal ij.2, ∑ cd ∈ antidiagonal ij.1,
        F cd.1 ab.1 cd.2 ab.2 := by
      apply sum_congr rfl
      intro ij _
      apply sum_congr rfl
      intro ab hab
      apply sum_congr rfl
      intro cd hcd
      rw [← (mem_antidiagonal.mp hab : ab.1+ab.2=ij.2),
        ← (mem_antidiagonal.mp hcd : cd.1+cd.2=ij.1), pow_add, pow_add]
      dsimp [F]
      ring
    _ = ∑ uv ∈ antidiagonal j, ∑ ca ∈ antidiagonal uv.1, ∑ db ∈ antidiagonal uv.2,
        F ca.1 ca.2 db.1 db.2 := regroup j F
    _ = _ := sum_congr rfl (fun _ _ => sum_comm)

end
#print axioms transverseTerm_mul
#print axioms coefficient_zero_of_term_zero
#print axioms transverseTerm_mul_zero_lt
#print axioms coefficient_mul
#print axioms coefficient_mul_zero_lt
end QSR.TokamakTaylor
