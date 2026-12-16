import Assembly64
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
    {L M : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ : F}
omit [Algebra ℂ F] in
theorem sum_reduce67 {s : Finset ℕ} {h : ℕ → F} {v : ℕ → ResidueField O}
    (p : ∀ i ∈ s, Reduces O (h i) (v i)) :
    Reduces O (∑ i ∈ s, h i) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Reduces.zero O
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (p i (Finset.mem_insert_self _ _)).add (ih fun j hj => p j (Finset.mem_insert_of_mem hj))

theorem small_der67 (bound : ∀ z ∈ M, μ * D z / z ∈ O)
    {x : F} (mx : x ∈ M) (p : Reduces O x 0) : Reduces O (μ * D x) 0 := by
  by_cases xz : x = 0
  · rw [xz,map_zero,mul_zero]
    exact Reduces.zero O
  have a : Reduces O (μ * D x / x) _ := Reduces.self (⟨_,bound x mx⟩ : O)
  have b := a.mul p
  rw [div_mul_cancel₀ _ xz,mul_zero] at b
  exact b

theorem nat_d67 (D : Derivation ℂ F F) (i : ℕ) : D (i:F) = 0 := by
  simpa only [map_natCast] using D.map_algebraMap (i:ℂ)

/-- Pairwise distinct logarithmic residues preclude cancellation. At each
step eliminate the last term, retaining only scalar multiples by integers. -/
theorem eliminate67 (lo : ConstantsIn O) (bound : ∀ z ∈ M, μ * D z / z ∈ O)
    (w b : ResidueField O) (nw : w ≠ 0) (s : Finset ℕ)
    (h : ℕ → F) (v : ℕ → ResidueField O)
    (p : ∀ i ∈ s, h i ∈ M ∧ Reduces O (h i) (v i) ∧
      Reduces O (μ * D (h i)) (((i:ResidueField O)*w-b)*v i))
    (small : Reduces O (∑ i ∈ s, h i) 0) :
    ∀ i ∈ s, v i = 0 := by
  letI : CharZero (ResidueField O) := lo.characteristic
  induction s using Finset.induction_on generalizing h v with
  | empty => simp
  | @insert j s hj ih =>
    have v0 := (sum_reduce67 fun i hi => (p i hi).2.1).unique small
    have md : (∑ i ∈ insert j s, h i) ∈ M := sum_mem fun i hi => (p i hi).1
    have sd := small_der67 bound md small
    rw [map_sum,Finset.mul_sum] at sd
    have v1 := (sum_reduce67 fun i hi => (p i hi).2.2).unique sd
    let k := fun i : ℕ => ((i:F)-j)*h i
    let u := fun i : ℕ => ((i:ResidueField O)-j)*v i
    have pk : ∀ i ∈ s, k i ∈ M ∧ Reduces O (k i) (u i) ∧
        Reduces O (μ * D (k i)) (((i:ResidueField O)*w-b)*u i) := by
      intro i hi
      obtain ⟨mem,pr,dr⟩ := p i (Finset.mem_insert_of_mem hi)
      have rn (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
      have r := (rn i).sub (rn j)
      refine ⟨mul_mem (sub_mem (natCast_mem M _) (natCast_mem M _)) mem,r.mul pr,?_⟩
      dsimp only [k,u]
      rw [Derivation.leibniz,map_sub,nat_d67,nat_d67,sub_self,smul_eq_mul,smul_eq_mul,
        mul_zero,add_zero,mul_left_comm]
      convert r.mul dr using 1
      ring
    have us : ∑ i ∈ s, u i = 0 := by
      apply mul_left_cancel₀ nw
      calc
        _ = ∑ i ∈ insert j s, w*u i := by
          rw [Finset.sum_insert hj,show u j = 0 by simp [u],mul_zero,zero_add,Finset.mul_sum]
        _ = (∑ i ∈ insert j s, ((i:ResidueField O)*w-b)*v i) -
            ((j:ResidueField O)*w-b)*(∑ i ∈ insert j s, v i) := by
          rw [Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by dsimp [u]; ring
        _ = _ := by rw [v0,v1,mul_zero,sub_zero,mul_zero]
    have sk := sum_reduce67 fun i hi => (pk i hi).2.1
    rw [us] at sk
    have uz := ih k u pk sk
    have vz : ∀ i ∈ s, v i = 0 := by
      intro i hi
      have ne : i ≠ j := by rintro rfl; exact hj hi
      exact (mul_eq_zero.mp (uz i hi)).resolve_left
        (sub_ne_zero.mpr (Nat.cast_injective.ne ne))
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|m
    · rw [Finset.sum_insert hj,Finset.sum_eq_zero vz,add_zero] at v0
      exact v0
    · exact vz i m

end QSR.Integration.Ord.AxisField.Lower
