import Base67
import Strict67

/-! Factor a nonzero integral rational function as a nonnegative power of t
times a unit whose scaled derivative is small. The coefficient field need not
be stable under the derivation. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing Polynomial
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000

variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
    {E L M : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}

theorem factor_poly75 (el : E ≤ L) (le : L ≤ M)
    (inc : ∀ x ∈ E, x ∈ O) (tl : t ∈ L) (small : Reduces O t 0)
    (de : ∀ x ∈ E, Reduces O (μ * D x) 0) (all : ∀ x ∈ M, μ * D x / x ∈ O)
    (p : E[X]) :
    aeval t p ≠ 0 → ∃ n : ℕ, ∃ u ∈ L, ∃ v : ResidueField O, v ≠ 0 ∧
      Reduces O u v ∧ Reduces O (μ * D u) 0 ∧ aeval t p = t^n * u := by
  refine p.recOnHorner ?_ ?_ ?_
  · rw [map_zero]
    exact fun bad => (bad rfl).elim
  · intro f a cf ha _ _
    have q := polynomial_mem67 t inc small f.divX
    have z : Reduces O (aeval t f) 0 := by
      have e := f.divX_mul_X_add
      rw [cf,map_zero,add_zero] at e
      rw [← e,map_mul,aeval_X]
      simpa only [mul_zero] using (Reduces.self (⟨_,q⟩ : O)).mul small
    have dz := small_der67 all (le (eval_in el tl f)) z
    obtain ⟨v,nv,r⟩ := base_unit67 inc a ha
    refine ⟨0,aeval t (f+C a),eval_in el tl _,v,nv,?_,?_,by rw [pow_zero,one_mul]⟩
    · rw [map_add,aeval_C]
      simpa only [zero_add] using z.add r
    · rw [map_add,aeval_C,Derivation.map_add,mul_add]
      simpa only [zero_add] using dz.add (de _ a.property)
  · intro f _ ih ne
    rw [map_mul,aeval_X] at ne ⊢
    obtain ⟨n,u,hu,v,nv,ru,du,eq⟩ := ih (left_ne_zero_of_mul ne)
    exact ⟨n+1,u,hu,v,nv,ru,du,by rw [eq,pow_succ]; ring⟩

theorem factor_rat75 (le : L ≤ M) (inc : ∀ x ∈ E, x ∈ O) (tn : t ≠ 0)
    (small : Reduces O t 0) (eq : L = (IntermediateField.adjoin E {t}).restrictScalars ℂ)
    (de : ∀ x ∈ E, Reduces O (μ * D x) 0) (all : ∀ x ∈ M, μ * D x / x ∈ O)
    {x : F} (hx : x ∈ L) (nx : x ≠ 0) (ix : x ∈ O) :
    ∃ n : ℕ, ∃ u ∈ L, ∃ v : ResidueField O, v ≠ 0 ∧
      Reduces O u v ∧ Reduces O (μ * D u) 0 ∧ x = t^n * u := by
  have el : E ≤ L := by
    rw [eq]
    exact fun z hz => (IntermediateField.adjoin E {t}).algebraMap_mem ⟨z,hz⟩
  have tl : t ∈ L := by
    rw [eq]
    exact IntermediateField.subset_adjoin E _ (Set.mem_singleton _)
  rw [eq] at hx
  obtain ⟨p,q,e⟩ := (IntermediateField.mem_adjoin_simple_iff E (α:=t) x).mp hx
  have np : aeval t p ≠ 0 := by
    intro hp
    rw [hp,zero_div] at e
    exact nx e
  have nq : aeval t q ≠ 0 := by
    intro hq
    rw [hq,div_zero] at e
    exact nx e
  obtain ⟨i,u,hu,a,na,ru,du,pu⟩ := factor_poly75 el le inc tl small de all p np
  obtain ⟨j,v,hv,b,nb,rv,dv,qv⟩ := factor_poly75 el le inc tl small de all q nq
  rw [pu,qv] at e
  have nv := rv.nonzero nb
  have ji : j ≤ i := by
    by_contra! lt
    have xval : Reduces O x _ := Reduces.self (⟨_,ix⟩ : O)
    have bad := (xval.mul rv).mul (small.pow (j-i))
    have pow : t^(j-i)*t^i = t^j := by rw [← pow_add,Nat.sub_add_cancel lt.le]
    have rel : x*v*t^(j-i) = u := by
      apply mul_right_cancel₀ (pow_ne_zero i tn)
      rw [mul_assoc,pow,mul_assoc,mul_comm v,mul_comm u]
      rw [e,div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ tn) nv)]
    rw [rel,zero_pow (by omega : j-i ≠ 0),mul_zero] at bad
    exact na (ru.unique bad)
  refine ⟨i-j,u/v,div_mem hu hv,a/b,div_ne_zero na nb,ru.div rv nb,?_,?_⟩
  · have dd := ((du.mul rv).sub (ru.mul dv)).div (rv.pow 2) (pow_ne_zero _ nb)
    rw [zero_mul,mul_zero,sub_zero,zero_div] at dd
    rw [deriv_div D u v nv]
    convert dd using 1
    ring
  · rw [e,pow_sub₀ _ tn ji]
    ring

theorem integral_rat75 (con : ConstantsIn O) (le : L ≤ M) (inc : ∀ x ∈ E, x ∈ O)
    (tn : t ≠ 0) (small : Reduces O t 0)
    (eq : L = (IntermediateField.adjoin E {t}).restrictScalars ℂ)
    (de : ∀ x ∈ E, Reduces O (μ * D x) 0) (all : ∀ x ∈ M, μ * D x / x ∈ O) :
    ∀ x ∈ L, x ∈ O → Reduces O (μ * D x) 0 := by
  intro x hx ix
  by_cases nx : x = 0
  · rw [nx,map_zero,mul_zero]
    simpa only [map_zero] using con.specialize 0
  obtain ⟨n,u,_,v,_,r,d,e⟩ := factor_rat75 le inc tn small eq de all hx nx ix
  by_cases hn : n = 0
  · rw [hn,pow_zero,one_mul] at e
    rwa [e]
  apply small_der67 all (le hx)
  rw [e]
  simpa only [zero_pow hn,zero_mul] using (small.pow n).mul r

end QSR.Integration.Ord.AxisField.Lower
