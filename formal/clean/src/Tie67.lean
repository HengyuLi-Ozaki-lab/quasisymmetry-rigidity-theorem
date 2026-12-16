import TieBase67
/-! A nonzero algebraic element has a positive power differing from an
element of the base field by a unit. This controls logarithmic derivatives
without extending the valuation to a normal closure. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
variable {F : Type} [Field F]

theorem tie67 (O : ValuationSubring F) (x : ℕ → F) (s : Finset ℕ)
    (nz : ∃ i ∈ s, x i ≠ 0) (eq : ∑ i ∈ s, x i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0 ∧ x i / x j ∈ O ∧ x j / x i ∈ O := by
  obtain ⟨l,hl,nl,good⟩ := largest67 O x s nz
  let q : ℕ → O := fun i => if h : i ∈ s then ⟨x i / x l,good i h⟩ else 0
  have qval (i : ℕ) (hi : i ∈ s) : (q i:F) = x i / x l := by
    simp only [q,dif_pos hi]
  have ql : q l = 1 := Subtype.ext ((qval l hl).trans (div_self nl))
  have sum : ∑ i ∈ s, q i = 0 := by
    apply Subtype.ext
    change O.subtype (∑ i ∈ s, q i) = O.subtype 0
    rw [map_sum,map_zero,Finset.sum_congr rfl
      (show ∀ i ∈ s, O.subtype (q i) = x i / x l from qval),
      ← Finset.sum_div,eq,zero_div]
  have another : ∃ i ∈ s, i ≠ l ∧ residue O (q i) ≠ 0 := by
    by_contra bad
    have vanish (i : ℕ) (hi : i ∈ s) (ne : i ≠ l) : residue O (q i) = 0 := by
      by_contra n
      exact bad ⟨i,hi,ne,n⟩
    have die := congrArg (residue O) sum
    rw [map_sum,Finset.sum_eq_single_of_mem l hl vanish,ql,map_one,map_zero] at die
    exact one_ne_zero die
  obtain ⟨i,hi,ne,ri⟩ := another
  have red : Reduces O (x i / x l) (residue O (q i)) := ⟨q i,qval i hi,rfl⟩
  have nn := red.nonzero ri
  have ni : x i ≠ 0 := by
    intro z
    rw [z,zero_div] at nn
    exact nn rfl
  have inv := Fast.as_member (red.inv ri)
  rw [inv_div] at inv
  exact ⟨i,hi,l,hl,ne,ni,nl,good i hi,inv⟩

variable [Algebra ℂ F] {O : ValuationSubring F} {M L : IntermediateField ℂ F}
  {D : Derivation ℂ F F} {μ : F}

theorem algebraic_tie67 (O : ValuationSubring F) {x : F} (nx : x ≠ 0) (ax : IsAlgebraic L x) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a ∈ L, a ≠ 0 ∧ a*x^n ∈ O ∧ (a*x^n)⁻¹ ∈ O := by
  obtain ⟨s,a,ha,nz,z⟩ := terms67 nx ax
  obtain ⟨i,hi,j,hj,ne,ni,nj,unit,rev⟩ := tie67 O (fun i => a i * x^i) s nz z
  have step {u v : ℕ} (hu : u ∈ s) (hv : v ∈ s) (lt : v < u)
      (nu : a u*x^u ≠ 0) (nv : a v*x^v ≠ 0)
      (ab : a u*x^u / (a v*x^v) ∈ O) (ba : a v*x^v / (a u*x^u) ∈ O) :
      ∃ n : ℕ, n ≠ 0 ∧ ∃ a ∈ L, a ≠ 0 ∧ a*x^n ∈ O ∧ (a*x^n)⁻¹ ∈ O := by
    have gu : a u ≠ 0 := left_ne_zero_of_mul nu
    have gv : a v ≠ 0 := left_ne_zero_of_mul nv
    have h : a u / a v * x^(u-v) = a u*x^u / (a v*x^v) := by
      rw [pow_sub₀ _ nx lt.le]
      ring
    refine ⟨u-v,by omega,a u / a v,L.div_mem (ha u hu) (ha v hv),
      div_ne_zero gu gv,?_,?_⟩
    · rwa [h]
    · rwa [h,inv_div]
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact step hj hi lt nj ni rev unit
  · exact step hi hj lt ni nj unit rev

theorem log_monomial67 {a x : F} (D : Derivation ℂ F F) (μ : F) {n : ℕ}
    (hn : n ≠ 0) (ha : a ≠ 0) (hx : x ≠ 0) :
    μ * D (a*x^n) / (a*x^n) - μ * D a / a = (n:F) * (μ * D x / x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,
    smul_eq_mul,show k.succ - 1 = k from rfl,pow_succ]
  rw [sub_eq_iff_eq_add,div_eq_iff (mul_ne_zero ha (mul_ne_zero (pow_ne_zero k hx) hx)),add_mul,
    show (k.succ:F) * (μ * D x / x) * (a * (x^k*x)) =
       (k.succ:F) * a * x^k * ((μ * D x / x)*x) by ring,
    show (μ * D a / a) * (a * (x^k*x)) =
       ((μ * D a / a)*a) * (x^k*x) by ring,
    div_mul_cancel₀ _ hx,div_mul_cancel₀ _ ha]
  ring

theorem log_bound67 (con : ConstantsIn O) (le : L ≤ M) (alg : ∀ x ∈ M, IsAlgebraic L x)
    (base : ∀ x ∈ L, μ * D x / x ∈ O) (reg : ∀ x ∈ M, x ∈ O → μ * D x ∈ O) :
    ∀ x ∈ M, μ * D x / x ∈ O := by
  intro x hx
  by_cases nx : x = 0
  · rw [nx,div_zero]
    exact O.zero_mem
  obtain ⟨n,hn,a,ha,na,u,v⟩ := algebraic_tie67 O nx (alg x hx)
  have rr := reg _ (M.mul_mem (le ha) (pow_mem hx n)) u
  have product := O.toSubring.mul_mem rr v
  rw [← div_eq_mul_inv] at product
  have diff := O.toSubring.sub_mem product (base a ha)
  rw [log_monomial67 D μ hn na nx] at diff
  have inv := con ((n:ℂ)⁻¹)
  rw [map_inv₀,map_natCast] at inv
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have final := O.toSubring.mul_mem inv diff
  rwa [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)] at final

end QSR.Integration.Ord.AxisField.Lower
