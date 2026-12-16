import Eliminate67
import TieBase67
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
    {L M : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ : F}

theorem divided_der67 (D : Derivation ℂ F F) (μ a x z : F) (nx : x ≠ 0)
    (nz : z ≠ 0) (i : ℕ) :
    μ * D (a*x^i/z) =
    (μ * D a / a + (i:F)*(μ*D x/x) - μ*D z/z)*(a*x^i/z) := by
  by_cases na : a = 0
  · simp [na]
  cases i with
  | zero =>
    simp only [pow_zero,mul_one,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,
      smul_eq_mul,Nat.cast_zero,zero_mul,add_zero]
    field_simp
    ring
  | succ i =>
    simp only [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,Derivation.leibniz_pow,
      Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul,show i.succ - 1 = i from rfl]
    rw [pow_succ]
    field_simp
    ring

theorem strict67 (con : ConstantsIn O) (le : L ≤ M) (alg : ∀ x ∈ M, IsAlgebraic L x)
    (base : ∀ x ∈ L, Reduces O (μ * D x / x) 0) (all : ∀ x ∈ M, μ * D x / x ∈ O) :
    ∀ x ∈ M, Reduces O (μ * D x / x) 0 := by
  intro x mx
  by_cases nx : x = 0
  · rw [nx,div_zero]; exact Reduces.zero O
  obtain ⟨s,a,ma,ne,eq⟩ := terms67 nx (alg x mx)
  obtain ⟨l,ls,nz,top⟩ := largest67 O (fun i => a i * x^i) s ne
  let z := a l*x^l
  have mz : z ∈ M := mul_mem (le (ma l ls)) (pow_mem mx l)
  have rw' : Reduces O (μ * D x / x) _ := Reduces.self (⟨_,all x mx⟩ : O)
  have rb : Reduces O (μ * D z / z) _ := Reduces.self (⟨_,all z mz⟩ : O)
  obtain ⟨w,rw'⟩ := (show ∃ w, Reduces O (μ * D x / x) w from ⟨_,rw'⟩)
  obtain ⟨b,rb⟩ := (show ∃ b, Reduces O (μ * D z / z) b from ⟨_,rb⟩)
  by_cases nw : w = 0
  · rwa [nw] at rw'
  let h (i : ℕ) := a i * x^i / z
  let v (i : ℕ) := if p : i ∈ s then residue O ⟨h i,top i p⟩ else 0
  have atv : ∀ i ∈ s, Reduces O (h i) (v i) := by
    intro i hi
    unfold v
    rw [dif_pos hi]
    exact Reduces.self (⟨h i,top i hi⟩ : O)
  have cert : ∀ i ∈ s, h i ∈ M ∧ Reduces O (h i) (v i) ∧
      Reduces O (μ * D (h i)) (((i:ResidueField O)*w-b)*v i) := by
    intro i hi
    refine ⟨div_mem (mul_mem (le (ma i hi)) (pow_mem mx i)) mz,atv i hi,?_⟩
    have n : Reduces O (i:F) i := ⟨(i:O),map_natCast O.subtype _,map_natCast _ _⟩
    have q := (((base (a i) (ma i hi)).add (n.mul rw')).sub rb).mul (atv i hi)
    rw [zero_add] at q
    unfold h
    rw [divided_der67 D μ _ x z nx nz]
    exact q
  have sm : Reduces O (∑ i ∈ s, h i) 0 := by
    dsimp only [h]
    rw [← Finset.sum_div,eq,zero_div]
    exact Reduces.zero O
  have zero := eliminate67 con all w b nw s h v cert sm l ls
  have r := atv l ls
  change Reduces O (z/z) (v l) at r
  rw [div_self nz,zero] at r
  exact (zero_ne_one (r.unique (Reduces.one O))).elim

end QSR.Integration.Ord.AxisField.Lower
