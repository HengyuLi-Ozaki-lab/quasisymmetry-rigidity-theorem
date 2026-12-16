import BodyCore

/-! Inverse label maps and tensor transport on the normalized conic.
The second index of each convolution is the transverse Y degree. -/
noncomputable section
namespace QSR.Integration.Ord.Lead.Perm.Body.AtPoint
open QSR.Projection.Gauged

variable (p : AtPoint)

theorem ρ_ne : p.ρ ≠ 0 := by
  have hs : p.σ ≠ 0 := by
    intro hz
    have := p.hs
    simp [hz] at this
  exact mul_ne_zero hs (pow_ne_zero _ p.hf.ne')

theorem tensor_L_scale (a : ℝ) (u : Triple) :
    p.L (scale a u) = scale a (p.L u) := by
  ext <;> simp [scale,L] <;> ring

theorem tensor_back_scale (a : ℝ) (u : Triple) :
    p.back (scale a u) = scale a (p.back u) := by
  ext <;> simp [scale,back] <;> ring

theorem tensor_L_back (u : Triple) : p.L (p.back u) = u := by
  have hx := p.hx.ne'
  have hc := p.hc.ne'
  rcases sq_eq_one_iff.mp p.hs with h | h <;>
    ext <;> simp [L,back,h] <;> field_simp <;> ring

theorem tensor_back_L (u : Triple) : p.back (p.L u) = u := by
  have hx := p.hx.ne'
  have hc := p.hc.ne'
  rcases sq_eq_one_iff.mp p.hs with h | h <;>
    ext <;> simp [L,back,h] <;> field_simp <;> ring

theorem tensor_scale_cancel (a b : ℝ) (u : Triple) (h : a*b = 1) :
    scale a (scale b u) = u := by
  ext <;> simp [scale,← mul_assoc,h]

theorem lift_lower (a b : ℝ) (A : Jets) (h : a*b = 1) :
    p.lift a (p.lower b A) = A := by
  funext n i
  simp only [lift,lower,p.tensor_L_scale,p.tensor_L_back]
  apply tensor_scale_cancel
  have hr := p.ρ_ne
  rw [mul_comm a, mul_assoc, ← mul_div_assoc, h, mul_one_div_cancel (pow_ne_zero _ hr)]

theorem lower_lift (b a : ℝ) (A : Jets) (h : b*a = 1) :
    p.lower b (p.lift a A) = A := by
  funext n i
  simp only [lift,lower,p.tensor_back_scale,p.tensor_back_L]
  apply tensor_scale_cancel
  have hr := p.ρ_ne
  rw [mul_comm, mul_comm a, mul_assoc, ← mul_div_assoc, mul_comm a b, h,
    mul_one_div_cancel (pow_ne_zero _ hr)]

theorem tensor_metric (u v : Triple) : dot (p.L u) (p.L v) = p.metric u v := by
  have hx := p.hx.ne'
  have hc := p.hc.ne'
  have q : p.c^2+p.y^2 = p.x^2*(p.M-p.x^2) := by rw [p.conic]; ring
  rcases sq_eq_one_iff.mp p.hs with h | h <;>
    simp only [L,dot,metric,h] <;> field_simp <;>
    linear_combination p.x^2 * p.c^3 * u.2.1 * v.2.1 * q

theorem tensor_dot (a b : ℝ) (u v : Triple) :
    dot (scale a (p.L u)) (scale b (p.L v)) = a*b*p.metric u v := by
  rw [← p.tensor_metric]
  simp only [dot,scale]
  ring

theorem tensor_volume (a b d : ℝ) (u v w : Triple) :
    dot (scale a (p.L u)) (cross (scale b (p.L v)) (scale d (p.L w))) =
    a*b*d*p.σ*dot u (cross v w) := by
  have hx := p.hx.ne'
  have hc := p.hc.ne'
  simp only [dot,cross,scale,L]
  field_simp
  ring

theorem tensor_lift_sum {ι : Type} (I : Finset ι) (F : ι → Triple) (a : ℝ) :
    scale a (p.L (∑ i ∈ I, F i)) = ∑ i ∈ I, scale a (p.L (F i)) := by
  let φ : Triple →+ Triple :=
    { toFun := fun u => scale a (p.L u)
      map_zero' := by ext <;> simp [scale,L]
      map_add' := by intros; ext <;> simp [scale,L] <;> ring }
  exact map_sum φ F I

theorem tensor_dot_sum {ι : Type} (I : Finset ι) (F : ι → Triple) (u : Triple) :
    dot u (∑ i ∈ I, F i) = ∑ i ∈ I, dot u (F i) := by
  let φ : Triple →+ ℝ :=
    { toFun := fun v => dot u v
      map_zero' := by simp [dot]
      map_add' := by intros; simp [dot]; ring }
  exact map_sum φ F I

theorem tensor_weight_mul (a b : ℝ) {i j : ℕ} (hj : j ≤ i) :
    a*p.ρ^j*(b*p.ρ^(i-j)) = a*b*p.ρ^i := by
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hj]

theorem conv_dot (a b : ℝ) (A B : Jets) :
    conv dot (p.lift a A) (p.lift b B) = p.weight (a*b) (conv p.metric A B) := by
  funext n i
  simp only [conv,weight,lift,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j hj
  rw [p.tensor_dot, p.tensor_weight_mul a b (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem conv_scale (a b : ℝ) (q : Form) (B : Jets) :
    conv scale (p.weight a q) (p.lift b B) = p.lift (a*b) (conv scale q B) := by
  funext n i
  simp only [conv,weight,lift,p.tensor_lift_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j hj
  rw [p.tensor_L_scale, ← p.tensor_weight_mul a b (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  ext <;> simp [scale] <;> ring

theorem conv_volume (a b d : ℝ) (A B C : Jets) :
    conv dot (p.lift a A) (conv cross (p.lift b B) (p.lift d C)) =
    p.weight (a*b*d*p.σ) (conv dot A (conv cross B C)) := by
  funext n i
  simp only [conv,weight,lift,tensor_dot_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro s hs
  rw [p.tensor_volume, mul_assoc (a*p.ρ^j) (b*p.ρ^s),
    p.tensor_weight_mul b d (Nat.le_of_lt_succ (Finset.mem_range.mp hs)),
    p.tensor_weight_mul a (b*d) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  ring

end QSR.Integration.Ord.Lead.Perm.Body.AtPoint
