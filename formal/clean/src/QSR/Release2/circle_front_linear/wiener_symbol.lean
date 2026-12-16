import Mathlib
noncomputable section
namespace QSR.MagneticWiener
open Complex
abbrev Freq := Fin 3 → ℤ
abbrev Vec := Fin 3 → ℂ

def length₁ (k : Freq) : ℝ := |(k 0:ℝ)|+|(k 1:ℝ)|+|(k 2:ℝ)|
def square (k : Freq) : ℝ := (k 0:ℝ)^2+(k 1:ℝ)^2+(k 2:ℝ)^2
def size₁ (v : Vec) : ℝ := ‖v 0‖+‖v 1‖+‖v 2‖
def cross (k : Freq) (v : Vec) : Vec := ![k 1*v 2-k 2*v 1,k 2*v 0-k 0*v 2,k 0*v 1-k 1*v 0]
def divSymbol (k : Freq) (v : Vec) : ℂ := I*(k 0*v 0+k 1*v 1+k 2*v 2)
def curlSymbol (k : Freq) (v : Vec) : Vec := fun i => I*cross k v i
def leftInverse (k : Freq) (d : ℂ) (c : Vec) : Vec :=
  fun j => -I*((k j:ℂ)*d-cross k c j)/(square k:ℂ)

private theorem length_nonneg (k : Freq) : 0 ≤ length₁ k := by unfold length₁; positivity
private theorem size_nonneg (v : Vec) : 0 ≤ size₁ v := by unfold size₁; positivity

private theorem length_ge_one {k : Freq} (h : k≠0) : 1 ≤ length₁ k := by
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! all
    exact h (funext all)
  have one : (1 : ℝ) ≤ |(k i:ℝ)| := by exact_mod_cast Int.one_le_abs hi
  unfold length₁
  fin_cases i
  all_goals first | change 1 ≤ |(k 0 : ℝ)| at one | change 1 ≤ |(k 1 : ℝ)| at one | change 1 ≤ |(k 2 : ℝ)| at one
  all_goals
    linarith [abs_nonneg (k 0:ℝ), abs_nonneg (k 1:ℝ), abs_nonneg (k 2:ℝ)]

private theorem cauchy_length (k : Freq) : (length₁ k)^2 ≤ 3*square k := by
  unfold length₁ square
  nlinarith [sq_nonneg (|(k 0:ℝ)|-|(k 1:ℝ)|),sq_nonneg (|(k 0:ℝ)|-|(k 2:ℝ)|),
    sq_nonneg (|(k 1:ℝ)|-|(k 2:ℝ)|), sq_abs (k 0:ℝ), sq_abs (k 1:ℝ), sq_abs (k 2:ℝ)]

private theorem square_pos {k : Freq} (hk : k≠0) : 0<square k := by
  have h := length_ge_one hk
  nlinarith [cauchy_length k, sq_nonneg (length₁ k-1)]

theorem left_inverse_of_div_curl (k : Freq) (u : Vec) :
    leftInverse k (divSymbol k u) (curlSymbol k u) = if k=0 then 0 else u := by
  by_cases hk : k=0
  · subst k
    ext j
    simp [leftInverse,square]
  rw [if_neg hk]
  have den : (square k:ℂ)≠0 := by exact_mod_cast (square_pos hk).ne'
  ext1 j
  apply (div_eq_iff den).mpr
  fin_cases j <;> simp [divSymbol,curlSymbol,cross,square] <;> ring_nf <;> simp [I_sq,add_assoc]

private theorem normprod (z : ℤ) (u : ℂ) : ‖(z:ℂ)*u‖=|(z:ℝ)| *‖u‖ := by simp [norm_mul]

private theorem triangle (k l m : ℤ) (d a b : ℂ) :
    ‖(k:ℂ)*d-((l:ℂ)*a-(m:ℂ)*b)‖ ≤ |(k:ℝ)| *‖d‖+|(l:ℝ)| *‖a‖+|(m:ℝ)| *‖b‖ := by
  calc _ ≤ ‖(k:ℂ)*d‖ + ‖(l:ℂ)*a-(m:ℂ)*b‖ := norm_sub_le .. 
    _ ≤ ‖(k:ℂ)*d‖ + (‖(l:ℂ)*a‖+‖(m:ℂ)*b‖) := add_le_add_left (norm_sub_le ..) _
    _ = _ := by simp only [normprod]; ring

private theorem numerator (k : Freq) (d : ℂ) (c : Vec) :
    size₁ (fun j => (k j:ℂ)*d-cross k c j) ≤ length₁ k*(‖d‖+size₁ c) := by
  have s₁ := triangle (k 0) (k 1) (k 2) d (c 2) (c 1)
  have s₂ := triangle (k 1) (k 2) (k 0) d (c 0) (c 2)
  have s₃ := triangle (k 2) (k 0) (k 1) d (c 1) (c 0)
  simp [size₁,length₁,cross] at *
  nlinarith [mul_nonneg (abs_nonneg (k 0:ℝ)) (norm_nonneg (c 0)),
    mul_nonneg (abs_nonneg (k 1:ℝ)) (norm_nonneg (c 1)),
    mul_nonneg (abs_nonneg (k 2:ℝ)) (norm_nonneg (c 2))]

theorem wiener_symbol_bound (k : Freq) (d : ℂ) (c : Vec) :
    (1+length₁ k)*size₁ (leftInverse k d c) ≤ 6*(‖d‖+size₁ c) := by
  by_cases hz : k=0
  · subst k
    simpa [leftInverse,length₁,square,size₁] using
      (show 0 ≤ 6*(‖d‖+size₁ c) from mul_nonneg (by norm_num) (add_nonneg (norm_nonneg _) (size_nonneg c)))
  have hk := length_ge_one hz
  have hs := square_pos hz
  have point (i : Fin 3) : ‖leftInverse k d c i‖ = ‖(k i:ℂ)*d-cross k c i‖/square k := by
    simp [leftInverse,norm_div,norm_mul,abs_of_pos hs]
  have normForm : size₁ (leftInverse k d c) = size₁ (fun j => (k j:ℂ)*d-cross k c j)/square k := by
    simp only [size₁,point,add_div]
  have L : (1+length₁ k)*length₁ k ≤ 6*square k := by
    have cmp := mul_nonneg (length_nonneg k) (sub_nonneg.mpr hk)
    nlinarith [cauchy_length k]
  rw [normForm, ← mul_div_assoc]
  apply (div_le_iff₀ hs).mpr
  calc _ ≤ (1+length₁ k)*(length₁ k*(‖d‖+size₁ c)) :=
             mul_le_mul_of_nonneg_left (numerator ..) (by linarith)
    _ = ((1+length₁ k)*length₁ k)*(‖d‖+size₁ c) := by ring
    _ ≤ (6*square k)*(‖d‖+size₁ c) := mul_le_mul_of_nonneg_right L (add_nonneg (norm_nonneg _) (size_nonneg _))
    _ = _ := by ring

/-- Bounded gain of one full Wiener weight, for actual infinite coefficient
families (the estimates do not require finite Fourier support). -/
theorem wiener_reconstruction_bound (d : Freq → ℂ) (c : Freq → Vec)
    (data : Summable (fun k => ‖d k‖+size₁ (c k))) :
    Summable (fun k => (1+length₁ k)*size₁ (leftInverse k (d k) (c k))) ∧
    (∑' k, (1+length₁ k)*size₁ (leftInverse k (d k) (c k))) ≤ 6*∑' k, (‖d k‖+size₁ (c k)) := by
  have scaled := data.mul_left (6:ℝ)
  have lhs := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (by linarith [length_nonneg k] : 0 ≤ 1+length₁ k) (size_nonneg _))
    (fun k => wiener_symbol_bound k (d k) (c k)) scaled
  refine ⟨lhs, ?_⟩
  simpa only [tsum_mul_left] using lhs.tsum_le_tsum (fun k => wiener_symbol_bound k (d k) (c k)) scaled

#print axioms left_inverse_of_div_curl
#print axioms wiener_symbol_bound
#print axioms wiener_reconstruction_bound
end QSR.MagneticWiener
