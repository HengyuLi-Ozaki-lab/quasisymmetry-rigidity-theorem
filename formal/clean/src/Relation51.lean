import Tangent51

/-! Turn algebraicity into a finite multiplicity relation, without any
assumption on ramification or on the rank of the valuation. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

open Polynomial
variable {O : ValuationSubring K} {F : Type} [Field F] [Algebra F K]

theorem subring_adjoin {R : Type} [CommRing R] [Algebra R K]
    (A : Subring K) (base : ∀ c, algebraMap R K c ∈ A) {y : K} (hy : y ∈ A)
    {x : K} (hx : x ∈ Algebra.adjoin R {y}) : x ∈ A := by
  induction hx using Algebra.adjoin_induction with
  | mem z hz => exact (Set.mem_singleton_iff.mp hz).symm ▸ hy
  | algebraMap c => exact base c
  | add _ _ _ _ hu hv => exact A.add_mem hu hv
  | mul _ _ _ _ hu hv => exact A.mul_mem hu hv

theorem switch_parameter {y t : K} (tr : Transcendental F y)
    (alg : IsAlgebraic (IntermediateField.adjoin F {t}) y) :
    IsAlgebraic (Algebra.adjoin F {y}) t := by
  by_contra tx
  have ne : t ≠ y := by
    rintro rfl
    exact tx (isAlgebraic_algebraMap
      (⟨t,Algebra.subset_adjoin (Set.mem_singleton t)⟩ : Algebra.adjoin F {t}))
  have ind : AlgebraicIndepOn F id ({y} : Set K) := by
    unfold AlgebraicIndepOn
    rw [algebraicIndependent_singleton_iff ⟨y,rfl⟩]
    exact tr
  have pair : AlgebraicIndepOn F id ({t,y} : Set K) := by
    refine (AlgebraicIndepOn.insert_iff (by simpa using ne : t ∉ ({y} : Set K))).mpr ⟨ind,?_⟩
    rw [Set.image_id]
    exact tx
  rw [Set.pair_comm] at pair
  have q := ((AlgebraicIndepOn.insert_iff (by simpa using ne.symm : y ∉ ({t} : Set K))).mp pair).2
  rw [Set.image_id] at q
  exact q (IntermediateField.isAlgebraic_adjoin_iff.mp alg)

theorem from_algebraic (A : Subring K) {t y : K} (base : ∀ c, algebraMap F K c ∈ A)
    (le : ∀ x ∈ A, x ∈ O) (ht : t ∈ A) (nt : t ≠ 0) (hy : y ∈ A)
    (stable : ∀ x ∈ A, t*δ x ∈ A) (rate : δ t ∈ A)
    (zero : Reduces O y 0) (alg : IsAlgebraic (IntermediateField.adjoin F {t}) y) :
    TangentData O t y := by
  refine ⟨A,δ t,le,stable,rfl,rate,hy,?_⟩
  have lift {x : K} (hx : x ∈ A) : ∃ v, Reduces O x v :=
    ⟨_,Reduces.self (⟨_,le x hx⟩ : O)⟩
  have unit {x : F} (nx : x ≠ 0) :
      ∃ v, Reduces O (algebraMap F K x) v ∧ v ≠ 0 := by
    obtain ⟨v,hv⟩ := lift (base x)
    obtain ⟨_,hw⟩ := lift (base (x⁻¹))
    refine ⟨v,hv,fun e => ?_⟩
    have bad := hv.mul hw
    rw [← map_mul,mul_inv_cancel₀ nx,map_one,e,zero_mul] at bad
    exact zero_ne_one (bad.unique (Reduces.one O))
  by_cases ny : y = 0
  · exact ⟨1,1,0,1,A.one_mem,A.zero_mem,Reduces.one O,one_ne_zero,by simp [ny]⟩
  have tr : Transcendental F y := by
    intro ha
    obtain ⟨x,hx,c,nc,eq⟩ := ha.exists_nonzero_eq_adjoin_mul
      (mem_nonZeroDivisors_iff_ne_zero.mpr ny)
    obtain ⟨v,rv,ne⟩ := unit nc
    obtain ⟨_,rx⟩ := lift (subring_adjoin A base hy hx)
    rw [← eq] at rv
    exact ne ((rv.unique (zero.mul rx)).trans (zero_mul _))
  obtain ⟨w,hw,q,nq,eq⟩ := (switch_parameter tr alg).exists_nonzero_eq_adjoin_mul
    (mem_nonZeroDivisors_iff_ne_zero.mpr nt)
  have aw := subring_adjoin A (R:=↥(Algebra.adjoin F {y}))
    (fun c => by change (c:K) ∈ A;exact subring_adjoin A base hy c.property) ht hw
  have hq : (q:K) ∈ (Polynomial.aeval (R:=F) y).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact q.property
  obtain ⟨p,hp⟩ := hq
  change aeval y p = (q:K) at hp
  change t*w = (q:K) at eq
  have pn : p ≠ 0 := by
    intro pe
    rw [pe,map_zero] at hp
    exact nq (Subtype.ext hp.symm)
  obtain ⟨l,fac,neq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn 0
  simp only [map_zero,sub_zero,X_dvd_iff] at fac neq
  have mem (f : Polynomial F) := subring_adjoin A base hy
    (Polynomial.aeval_mem_adjoin_singleton F (p:=f) y)
  obtain ⟨v,rv,ne⟩ := unit neq
  obtain ⟨z,hz⟩ := X_dvd_sub_C (p:=l)
  obtain ⟨_,rz⟩ := lift (mem z)
  refine ⟨rootMultiplicity 0 p,aeval y l,w,v,mem l,aw,?_,ne,?_⟩
  · have lval := congrArg (aeval y) hz
    rw [map_sub,map_mul,aeval_X,aeval_C] at lval
    rw [sub_eq_iff_eq_add.mp lval]
    simpa only [zero_mul,zero_add] using (zero.mul rz).add rv
  · rw [← hp,fac,map_mul,map_pow,aeval_X] at eq
    exact eq.symm

end QSR.Integration.Ord.AxisField.Lower
