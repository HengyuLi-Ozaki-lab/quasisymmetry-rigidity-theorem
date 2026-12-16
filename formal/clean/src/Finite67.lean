import Strict67
import Tie67
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
    {L M : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ : F}

noncomputable def regular67 (O : ValuationSubring F) (D : Derivation ℂ F F) (μ : F) : Subring F where
  carrier := {x | x ∈ O ∧ μ * D x ∈ O}
  zero_mem' := ⟨O.zero_mem,by simp [O.zero_mem]⟩
  one_mem' := ⟨O.one_mem,by simp [O.zero_mem]⟩
  add_mem' := by
    rintro a b ⟨am,ad⟩ ⟨bm,bd⟩
    refine ⟨O.toSubring.add_mem am bm,?_⟩
    rw [map_add,mul_add]
    exact O.toSubring.add_mem ad bd
  neg_mem' := by
    rintro a ⟨am,ad⟩
    refine ⟨O.toSubring.neg_mem am,?_⟩
    rw [map_neg,mul_neg]
    exact O.toSubring.neg_mem ad
  mul_mem' := by
    rintro a b ⟨am,ad⟩ ⟨bm,bd⟩
    refine ⟨O.toSubring.mul_mem am bm,?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,mul_left_comm μ a,mul_left_comm μ b]
    exact O.toSubring.add_mem (O.toSubring.mul_mem am bd) (O.toSubring.mul_mem bm ad)

theorem inv_regular67 {x : F} (p : x ∈ regular67 O D μ) (q : x⁻¹ ∈ O) :
    x⁻¹ ∈ regular67 O D μ := by
  refine ⟨q,?_⟩
  have d : μ * D x ∈ O := p.2
  rw [Derivation.leibniz_inv,smul_eq_mul,mul_left_comm]
  exact O.toSubring.mul_mem (O.toSubring.neg_mem (O.pow_mem q 2)) d

omit [Algebra ℂ F] in
theorem peak67 (O : ValuationSubring F) (f : F → F) (s : Finset F) :
    (∀ x ∈ s, f x ∈ O) ∨ (∃ y ∈ s, f y ∉ O ∧ ∀ x ∈ s, f x / f y ∈ O) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    have ne {z : F} (bad : z ∉ O) : z ≠ 0 := by rintro rfl; exact bad O.zero_mem
    rcases ih with ok|⟨j,jm,jb,js⟩
    · by_cases ib : f i ∈ O
      · exact Or.inl ((Finset.forall_mem_insert _ _ _).mpr ⟨ib,ok⟩)
      right
      refine ⟨i,Finset.mem_insert_self _ _,ib,?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|m
      · rw [div_self (ne ib)]; exact O.one_mem
      rw [div_eq_mul_inv]
      exact O.toSubring.mul_mem (ok x m) ((O.mem_or_inv_mem _).resolve_left ib)
    right
    by_cases b : f i / f j ∈ O
    · refine ⟨j,Finset.mem_insert_of_mem jm,jb,?_⟩
      simpa only [Finset.forall_mem_insert] using And.intro b js
    have ib : f i ∉ O := by
      intro m
      apply b
      rw [div_eq_mul_inv]
      exact O.toSubring.mul_mem m ((O.mem_or_inv_mem _).resolve_left jb)
    have c := (O.mem_or_inv_mem _).resolve_left b
    rw [inv_div] at c
    refine ⟨i,Finset.mem_insert_self _ _,ib,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|m
    · rw [div_self (ne ib)]; exact O.one_mem
    have h := O.toSubring.mul_mem (js x m) c
    rwa [div_mul_div_cancel₀ (ne jb)] at h

theorem log_from_generators67 (co : ConstantsIn O)
    (le : L ≤ M) (alg : ∀ x ∈ M, IsAlgebraic L x)
    (base : ∀ x ∈ L, μ * D x / x ∈ O)
    (R : Subring F) (rl : ∀ x ∈ R, x ∈ L) (ro : ∀ x ∈ R, x ∈ O)
    (s : Finset F) (ms : ∀ x ∈ s, x ∈ M ∧ x ∈ O)
    (cover : ∀ x ∈ M, x ∈ O → ∃ a b : F,
      a ∈ Subring.closure ((R : Set F) ∪ ↑s) ∧ b ∈ Subring.closure ((R : Set F) ∪ ↑s) ∧
      b ≠ 0 ∧ b⁻¹ ∈ O ∧ x=a/b) :
    ∀ x ∈ M, μ * D x / x ∈ O := by
  have lift (v : F) (hv : v ∈ O) (gen : ∀ x ∈ s, v*(μ*D x) ∈ O) :
      ∀ x ∈ M, (v*μ)*D x/x ∈ O := by
    have bd (x : F) (m : x ∈ L) : (v*μ)*D x/x ∈ O := by
      rw [mul_assoc,mul_div_assoc]
      exact O.toSubring.mul_mem hv (base x m)
    apply log_bound67 co le alg bd
    have ins : Subring.closure ((R : Set F) ∪ ↑s) ≤ regular67 O D (v*μ) := by
      apply Subring.closure_le.mpr
      rintro t (tr|ts)
      · refine ⟨ro t tr,?_⟩
        by_cases z : t = 0
        · rw [z,map_zero,mul_zero]; exact O.zero_mem
        have m := O.toSubring.mul_mem (bd t (rl t tr)) (ro t tr)
        rwa [div_mul_cancel₀ _ z] at m
      · exact ⟨(ms t ts).2, by rw [mul_assoc]; exact gen t ts⟩
    intro x xm xo
    obtain ⟨a,b,ma,mb,_,ib,rfl⟩ := cover x xm xo
    rw [div_eq_mul_inv]
    exact ((regular67 O D (v*μ)).mul_mem (ins ma) (inv_regular67 (ins mb) ib)).2
  rcases peak67 O (fun x => μ * D x) s with good|⟨y,my,out,upper⟩
  · simpa only [one_mul] using lift 1 O.one_mem (by simpa only [one_mul] using good)
  obtain ⟨v,eq,_,small⟩ := pole_inverse out
  have low : Reduces O (v:F) 0 := ⟨v,rfl,small⟩
  have reg := lift (v:F) v.property (by
    intro x mx
    rw [eq_inv_of_mul_eq_one_left eq,mul_comm,← div_eq_mul_inv]
    exact upper x mx)
  have tiny := strict67 co le alg (μ:=(v:F)*μ) (D:=D) (by
    intro x m
    have q : Reduces O (μ*D x/x) _ := Reduces.self (⟨_,base x m⟩ : O)
    have p := low.mul q
    rw [zero_mul] at p
    rw [mul_assoc,mul_div_assoc]
    exact p) reg
  obtain ⟨mem,ry⟩ := ms y my
  have t := (tiny y mem).mul (Reduces.self (⟨_,ry⟩ : O))
  have yn : y ≠ 0 := by rintro rfl; apply out; simp [O.zero_mem]
  change Reduces O ((v*μ*D y/y)*y) _ at t
  rw [div_mul_cancel₀ _ yn,zero_mul,mul_assoc,eq] at t
  exact (zero_ne_one (t.unique (Reduces.one O))).elim

end QSR.Integration.Ord.AxisField.Lower
