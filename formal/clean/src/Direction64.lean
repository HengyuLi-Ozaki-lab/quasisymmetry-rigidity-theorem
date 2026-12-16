import Linear64
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000

variable {F : Type} [Field F] {O : ValuationSubring F}

theorem largest64 (O : ValuationSubring F) (x : Fin 13 → F) (nz : x 12 ≠ 0)
    (s : Finset (Fin 13)) : ∃ l, x l ≠ 0 ∧ ∀ i ∈ s, x i / x l ∈ O := by
  induction s using Finset.induction_on with
  | empty => exact ⟨12,nz,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨l,hl,good⟩ := ih
    by_cases a : x i / x l ∈ O
    · refine ⟨l,hl,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with eq|mem
      · exact eq.symm ▸ a
      · exact good j mem
    have ni : x i ≠ 0 := by
      intro eq
      apply a
      rw [eq,zero_div]
      exact O.zero_mem
    have b := (O.mem_or_inv_mem (x i/x l)).resolve_left a
    rw [inv_div] at b
    refine ⟨i,ni,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with eq|mem
    · rw [eq,div_self ni]
      exact O.one_mem
    · have p := O.mul_mem _ _ (good j mem) b
      rwa [div_mul_div_cancel₀ hl] at p

def Direction64 (O : ValuationSubring F) (x : Fin 13 → F) (s : F)
    (y : Fin 13 → ResidueField O) : Prop :=
  s ≠ 0 ∧ Reduces O s 0 ∧ (∀ i, Reduces O (x i/s) (y i)) ∧ ∃ i, y i = 1

theorem direction64 {x : Fin 13 → F} (nz : x 12 ≠ 0) (hx : ∀ i, Reduces O (x i) 0) :
    ∃ s y, Direction64 O x s y := by
  obtain ⟨l,hl,good⟩ := largest64 O x nz Finset.univ
  let q (i : Fin 13) : O := ⟨_,good i (Finset.mem_univ i)⟩
  refine ⟨x l,fun i => residue O (q i),hl,hx l,fun i => ⟨q i,rfl,rfl⟩,l,?_⟩
  have e : q l = 1 := Subtype.ext (div_self hl)
  exact (congrArg (residue O) e).trans (map_one _)

theorem root64 [Algebra ℂ F] (lo : ConstantsIn O) {q : ResidueField O} (hq : q^2=8) :
    ∃ Q : ℂ, Q^2 = 8 ∧ Reduces O (algebraMap ℂ F Q) q := by
  obtain ⟨Q,hQ⟩ := IsAlgClosed.exists_pow_nat_eq (8:ℂ) (n:=2) (by decide)
  have eq : (putConstant lo Q)^2 = q^2 := by rw [← map_pow,hQ,hq,map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · exact ⟨Q,hQ,e ▸ lo.specialize Q⟩
  · have a : putConstant lo (-Q) = q := by rw [map_neg,e,neg_neg]
    exact ⟨-Q,by rw [neg_sq,hQ],a ▸ lo.specialize (-Q)⟩

end QSR.Integration.Ord.AxisField.Fast
