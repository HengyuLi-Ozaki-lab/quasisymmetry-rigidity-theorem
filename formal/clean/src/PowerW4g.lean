import BaseW4g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {E L M : IntermediateField ℂ K} {x y t A : K}

noncomputable def Comparable (O : ValuationSubring K) (x y : K) : Prop :=
  ∃ i j : ℕ, i ≠ 0 ∧ j ≠ 0 ∧ UnitAt O (x^i/y^j)

theorem positive (nt : t ≠ 0) (st : Reduces O t 0) (sx : Reduces O x 0)
    {i j n : ℕ} (nn : n ≠ 0) (u : UnitAt O (x^n*t^i/t^j)) :
    Comparable O x t := by
  rcases lt_or_ge i j with lt|ge
  · refine ⟨n,j-i,nn,by omega,?_⟩
    rw [pow_sub₀ _ nt lt.le,←div_eq_mul_inv,div_div_eq_mul_div]
    exact u
  · rw [mul_div_assoc,div_eq_mul_inv,←pow_sub₀ _ nt ge] at u
    obtain ⟨_,e,ne⟩ := u
    have v := (sx.pow n).mul (st.pow (i-j))
    rw [zero_pow nn,zero_mul] at v
    exact (ne (e.unique v)).elim

theorem compare (inc : ∀ x∈E, x ∈ O)
    (eq : L = (IntermediateField.adjoin E {t}).restrictScalars ℂ)
    (nt : t ≠ 0) (st : Reduces O t 0) (nx : x ≠ 0)
    (sx : Reduces O x 0) (alg : IsAlgebraic L x) : Comparable O x t := by
  obtain ⟨n,nn,a,ha,na,u,v⟩ := algebraic_tie67 O nx alg
  have h := UnitAt.ofInverse (mul_ne_zero na (pow_ne_zero n nx)) u v
  rw [eq] at ha
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E (α:=t) a).mp ha
  obtain ⟨np,nq⟩ := div_ne_zero_iff.mp na
  obtain ⟨i,b⟩ := peelPoly inc nt st p np
  obtain ⟨j,c⟩ := peelPoly inc nt st q nq
  apply positive (i:=i) (j:=j) nt st sx nn
  convert h.div (b.div c) using 1
  field_simp [nt,np,nq] <;> ring

theorem Comparable.square (h : Comparable O x t) : Comparable O x (t^2) := by
  obtain ⟨n,m,nn,nm,u⟩ := h
  refine ⟨n*2,m,by omega,nm,?_⟩
  rw [pow_mul,←pow_mul t,mul_comm 2 m,pow_mul t,←div_pow]
  exact u.pow 2

theorem Comparable.chain (h : Comparable O x A) (k : Comparable O y A) :
    Comparable O x y := by
  obtain ⟨n,m,nn,nm,u⟩ := h
  obtain ⟨i,j,ni,nj,v⟩ := k
  refine ⟨n*j,i*m,mul_ne_zero nn nj,mul_ne_zero ni nm,?_⟩
  have b := (u.pow j).div (v.pow m)
  rw [div_pow,div_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,mul_comm j m] at b
  have nt : A^(m*j) ≠ 0 := pow_ne_zero _ (by
    intro e
    exact (div_ne_zero_iff.mp u.ne).2 (by rw [e,zero_pow nm]))
  rwa [div_div_div_cancel_right₀ nt] at b

noncomputable def RankOne (O : ValuationSubring K) (M : IntermediateField ℂ K) (A : K) :=
  ∀ x ∈ M, x ≠ 0 → Reduces O x 0 → Comparable O x A

theorem rankOne (inc : ∀ x∈E, x ∈ O)
    (eq : L = (IntermediateField.adjoin E {t}).restrictScalars ℂ)
    (nt : t ≠ 0) (st : Reduces O t 0) (alg : ∀ x∈M, IsAlgebraic L x) :
    RankOne O M (t^2) := fun x m n s => (compare inc eq nt st n s (alg x m)).square

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

