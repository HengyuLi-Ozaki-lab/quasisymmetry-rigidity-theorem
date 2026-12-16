import ExtractBH
import ParameterBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


variable {q B U M R d A W : K}
noncomputable def solB (q : K) := -2/pq q
noncomputable def solU (q B : K) := -4+q*(B-2*q*B+2*B^2-2*q*B^2)
noncomputable def solR (q B : K) := 2*B-4*q*B+2*q^2*B^2-2*q^3*B^2
noncomputable def solM (q B U : K) := 4*(B-2*q*B+2*B^2-2*q*B^2)+U^2

theorem b1 (h : pq q≠0) : solB q-1=q^2*(solB q/2) := by
  have e : solB q*pq q= -2 := div_mul_cancel₀ _ h
  rw [pq] at e
  linear_combination -e/2

theorem b2 (h : pq q≠0) : al q=q^2*solB q ∧ ll q=2*q*solB q := by
  unfold al ll solB
  constructor <;> ring

theorem expandR (h : pq q≠0) :
    (1+al q)*ll q-4*al q-2*al q^2=q*solR q (solB q) := by
  rw [(b2 h).1,(b2 h).2]
  unfold solR
  ring

theorem solU_id (h : pq q≠0) : solR q (solB q)-2=q*solU q (solB q) := by
  unfold solR solU
  linear_combination (2-4*q)*(b1 h)

theorem solM_id (h : pq q≠0) :
    let B := solB q
    let R := solR q B
    let U := solU q B
    R^2-4+16*q=q^2*solM q B U := by
  intro B R U
  have e : R-2=q*U := solU_id h
  have l : U= -4+q*(B-2*q*B+2*B^2-2*q*B^2) := rfl
  unfold solM
  linear_combination (R+2+q*U)*e+4*q*l

theorem constDiv (co : ConstantsIn O) (n : ℕ) (hn : n≠0) (h : B∈O) :
    B/n∈O := by
  letI : CharZero (ResidueField O) := co.characteristic
  exact as_member ((Reduces.self (⟨_,h⟩ : O)).div (CubicI.num O n) (Nat.cast_ne_zero.mpr hn))

theorem reduceB (co : ConstantsIn O) (z : Reduces O q 0) :
    pq q≠0 ∧ Reduces O (solB q) 1 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have r := (zero_pow_q z).sub (CubicI.num O 2)
  norm_num at r
  have u := (CubicI.num O 2).neg
  have v := u.div r (by norm_num)
  norm_num at v
  exact ⟨r.nonzero (by norm_num),v⟩

theorem reduceR (co : ConstantsIn O) (z : Reduces O q 0) (rb : Reduces O B 1) :
    Reduces O (solR q B) 2 := by
  unfold solR
  have e := (((CubicI.num O 2).mul rb).sub (((CubicI.num O 4).mul z).mul rb)).add
    (((CubicI.num O 2).mul (z.pow 2)).mul (rb.pow 2))
  simpa using e.sub (((CubicI.num O 2).mul (z.pow 3)).mul (rb.pow 2))

theorem makeParam (co : ConstantsIn O) (z : Reduces O q 0) (nq : q≠0)
    (e : A=al q/(q*solR q (solB q))^2) :
    let B := solB q
    let R := solR q B
    let U := solU q B
    let M := solM q B U
    Param q B U M R (B/2) A ∧ Reduces O A (1/4) := by
  intro B R U M
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨hp,hb⟩ := reduceB co z
  have hr : Reduces O R 2 := reduceR co z hb
  have nr : R≠0 := hr.nonzero (by norm_num)
  have eq : A=B/R^2 := by
    rw [e,(b2 hp).1,mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 nq)]
  refine ⟨⟨nq,nr,b1 hp,solU_id hp,solM_id hp,?_⟩,?_⟩
  · rw [eq,mul_div_cancel₀ _ (pow_ne_zero _ nr)]
  · rw [eq]
    convert hb.div (hr.pow 2) (by norm_num) using 1
    norm_num

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
