import PairW4j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 160000000
set_option maxRecDepth 74000
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

variable {R : Subring K} {σ : ℕ → K}

theorem Layer.of_const {u : ℂ} (h : algebraMap ℂ K u ∈ R) :
    Layer R r A E (algebraMap ℂ K u) := by
  apply Layer.back h (le_refl 0)
  rw [hop,Derivation.map_algebraMap,mul_zero,Int.cast_zero,zero_mul,sub_zero]
  exact .next R.zero_mem (Next.zero R A E)

theorem Layer.neg (h : Layer R r A E x) : Layer R r A E (-x) := by
  have aux := (Layer.of_const (u:=-1) (by rw [map_neg,map_one];exact R.neg_mem R.one_mem)).mul h
  rwa [map_neg,map_one,neg_one_mul] at aux

/-- Membership and finite derivative conditions on actual generators. -/
def Seeds (O : ValuationSubring K) (M : IntermediateField ℂ K) (r A E : K)
    (R : Subring K) : Prop :=
  ∃ (l : ℕ) (f : Fin l → K),
    R = Subring.closure (Set.range f ∪ Set.range (algebraMap ℂ K)) ∧
    ∀ i, f i∈M ∧ f i∈O ∧ Layer R r A E (f i)

theorem Seeds.const (s : Seeds O M r A E R) (z : ℂ) : algebraMap ℂ K z∈R := by
  obtain ⟨l,f,eq,_⟩ := s
  rw [eq]
  exact Subring.subset_closure (.inr ⟨z,rfl⟩)

theorem Seeds.all (s : Seeds O M r A E R) (co : ConstantsIn O) :
    ∀ x ∈ R, x∈M ∧ x∈O ∧ Layer R r A E x := by
  obtain ⟨l,f,rfl,p⟩ := s
  let S := Set.range f ∪ Set.range (algebraMap ℂ K)
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x h =>
    have m : x ∈ Subring.closure S := Subring.subset_closure h
    rcases h with ⟨i,rfl⟩|⟨z,rfl⟩
    · exact p i
    · exact ⟨M.algebraMap_mem _,co _,.of_const m⟩
  | zero =>
    refine ⟨zero_mem _,O.zero_mem,?_⟩
    simpa only [map_zero] using Layer.of_const (r:=r) (A:=A) (E:=E) (u:=0)
      (R:=Subring.closure S) (by rw [map_zero];exact zero_mem _)
  | one =>
    refine ⟨one_mem _,O.one_mem,?_⟩
    simpa only [map_one] using Layer.of_const (r:=r) (A:=A) (E:=E) (u:=1)
      (R:=Subring.closure S) (by rw [map_one];exact one_mem _)
  | add x y _ _ i j =>
    exact ⟨add_mem i.1 j.1,O.add_mem _ _ i.2.1 j.2.1,i.2.2.add j.2.2⟩
  | neg x _ i =>
    exact ⟨neg_mem i.1,O.neg_mem _ i.2.1,i.2.2.neg⟩
  | mul x y _ _ i j =>
    exact ⟨mul_mem i.1 j.1,O.mul_mem _ _ i.2.1 j.2.1,i.2.2.mul j.2.2⟩

/-- Chart entries needed to make the three relative rates exact to first order. -/
structure Table (O : ValuationSubring K) (M : IntermediateField ℂ K) (r : K)
    (σ : ℕ → K) (R : Subring K) : Prop where
  seeds : Seeds O M r (σ 9) (base σ) R
  ma : σ 9∈R
  me : base σ∈R
  my : σ 10∈R
  mw : σ 11∈R
  mc : calm σ∈R
  md : drift σ∈R
  mp : coreP140.eval σ/σ 9∈R

theorem Table.regular (s : Table O M r σ R) (co : ConstantsIn O) (na : σ 9 ≠ 0)
    (eq : Rates σ r) : Regular O M r (σ 9) (base σ) (σ 10) R := by
  have z := s.seeds.all co
  refine ⟨fun x p => (z x p).2.1,fun x p => (z x p).1,fun x p => (z x p).2.2,?_,?_,?_⟩
  · refine ⟨s.ma,-(base σ * calm σ),⟨0,R.zero_mem,_,R.neg_mem s.mc,by ring⟩,?_⟩
    rw [hop,eq.a,Int.cast_zero];ring
  · refine ⟨s.me,base σ-coreP140.eval σ,⟨_,R.neg_mem s.mp,1,R.one_mem,?_⟩,?_⟩
    · field_simp [na];ring
    · rw [hop,eq.e,Int.cast_one];ring
  · refine ⟨s.my,base σ*calm σ,⟨0,R.zero_mem,_,s.mc,by ring⟩,?_⟩
    rw [hop,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add,eq.d];ring

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

