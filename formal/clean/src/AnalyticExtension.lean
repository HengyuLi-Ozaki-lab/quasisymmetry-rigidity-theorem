import AnalyticDeriv

/-! Extend a derivation through a fraction presentation, without
evaluating a quotient at a zero of its denominator. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField

theorem extend {A F : Type*} [CommRing A] [Field F] [Algebra ℂ A] [Algebra ℂ F]
    (i : A →ₐ[ℂ] F) (inj : Function.Injective i)
    (rep : ∀ x : F, ∃ a b : A, b ≠ 0 ∧ i a / i b = x) (d : Derivation ℂ A A) :
    ∃! δ : Derivation ℂ F F, ∀ a, δ (i a) = i (d a) := by
  have nz {a : A} (h : a ≠ 0) : i a ≠ 0 :=
    fun e => h (inj (e.trans (map_zero i).symm))
  have rep' (x : F) : ∃ a b, i b ≠ 0 ∧ i a = x * i b := by
    obtain ⟨a,b,h,e⟩ := rep x
    exact ⟨a,b,nz h,(div_eq_iff (nz h)).mp e⟩
  have rule (x : F) : ∃ v : F, ∀ a b, i b ≠ 0 → i a = x * i b →
      i (d a) = v * i b + x * i (d b) := by
    obtain ⟨a,b,hb,ab⟩ := rep' x
    let v := (i (d a) - x * i (d b)) / i b
    have dv : i (d a) = v * i b + x * i (d b) := by
      rw [← sub_eq_iff_eq_add]
      exact (div_eq_iff hb).mp rfl
    refine ⟨v,?_⟩
    intro c e _ ce
    have t : a * e = c * b := by
      apply inj
      rw [map_mul,map_mul,ab,ce]
      ring
    have z := congrArg (fun y => i (d y)) t
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul] at z
    rw [ab,ce,dv] at z
    apply mul_left_cancel₀ hb
    linear_combination -z
  choose rate hrate using rule
  have base (a : A) : rate (i a) = i (d a) := by
    have e := hrate (i a) a 1 (by simp) (by simp)
    simpa using e.symm
  have add (x y : F) : rate (x + y) = rate x + rate y := by
    obtain ⟨a,b,hb,ab⟩ := rep' x
    obtain ⟨c,e,he,ce⟩ := rep' y
    have h : i (b*e) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb he
    have z := hrate (x+y) (a*e+c*b) (b*e) h (by rw [map_add,map_mul,map_mul,map_mul,ab,ce]; ring)
    simp only [Derivation.leibniz,smul_eq_mul,Derivation.map_add,map_add,map_mul] at z
    rw [hrate x a b hb ab,hrate y c e he ce,ab,ce] at z
    apply mul_right_cancel₀ (mul_ne_zero hb he)
    linear_combination -z
  have mul (x y : F) : rate (x * y) = x * rate y + y * rate x := by
    obtain ⟨a,b,hb,ab⟩ := rep' x
    obtain ⟨c,e,he,ce⟩ := rep' y
    have h : i (b*e) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb he
    have z := hrate (x*y) (a*c) (b*e) h (by rw [map_mul,map_mul,ab,ce]; ring)
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul] at z
    rw [hrate x a b hb ab,hrate y c e he ce,ab,ce] at z
    apply mul_right_cancel₀ (mul_ne_zero hb he)
    linear_combination -z
  have smul (r : ℂ) (x : F) : rate (r • x) = r • rate x := by
    rw [Algebra.smul_def,Algebra.smul_def,mul,← i.commutes,base,
      Derivation.map_algebraMap,map_zero,mul_zero,add_zero]
  let δ : Derivation ℂ F F := Derivation.mk'
    { toFun := rate, map_add' := add, map_smul' := smul }
    (fun x y => mul x y)
  refine ⟨δ,base,?_⟩
  intro E Ebase
  apply Derivation.ext
  intro x
  obtain ⟨a,b,hb,ab⟩ := rep' x
  have z := congrArg E ab
  rw [Ebase,Derivation.leibniz,Ebase,smul_eq_mul,smul_eq_mul,hrate x a b hb ab] at z
  change E x = rate x
  apply mul_left_cancel₀ hb
  linear_combination -z

local instance axisModule : Module ℂ K := Algebra.toModule

theorem derivation_unique : ∃! δ : Derivation ℂ K K, ∀ a, δ (inc a) = inc (D a) :=
  extend inc inc_injective fractions D

def δ : Derivation ℂ K K := derivation_unique.choose

theorem δ_inc (a : R) : δ (inc a) = inc (D a) := derivation_unique.choose_spec.1 a

theorem deriv_div {F : Type*} [Field F] [Algebra ℂ F] (E : Derivation ℂ F F)
    (x y : F) (hy : y ≠ 0) :
    E (x / y) = (E x * y - x * E y) / y^2 := by
  have z := congrArg E (div_mul_cancel₀ x hy)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at z
  field_simp at z ⊢
  linear_combination z

theorem δ_frac (a b : R) (hb : b ≠ 0) :
    δ (inc a / inc b) = (inc (D a) * inc b - inc a * inc (D b)) / inc b ^ 2 := by
  rw [deriv_div δ (inc a) (inc b) (inc_ne hb), δ_inc, δ_inc]

theorem iterate_inc (a : R) (n : ℕ) : δ^[n] (inc a) = inc (D^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,δ_inc,Function.iterate_succ_apply']

end QSR.Integration.Ord.AxisField
