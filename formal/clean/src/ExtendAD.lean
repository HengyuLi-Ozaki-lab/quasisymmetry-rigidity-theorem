import SpecAD
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace EqualAD
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] {V : ValuationSubring F}
    {L : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}

theorem extension (con : ConstantsIn V) (tn : t ≠ 0)
    (small : Reduces V t 0) (eq : L = (IntermediateField.adjoin
      (⊥ : IntermediateField ℂ F) {t}).restrictScalars ℂ)
    (alg : ∀ x : F, IsAlgebraic L x) (dt : Reduces V (μ*D t/t) (-1)) (ns : μ≠0) (mm : μ∈V) :
    LogPlace V D (-μ) := by
  letI : CharZero (ResidueField V) := con.characteristic
  let E := (⊥ : IntermediateField ℂ F)
  have inc : ∀ x ∈ E, x∈V := by
    intro x hx
    obtain ⟨a,rfl⟩ := IntermediateField.mem_bot.mp hx
    exact con a
  have de : ∀ x ∈ E, Reduces V (μ*D x) 0 := by
    intro x hx
    obtain ⟨a,rfl⟩ := IntermediateField.mem_bot.mp hx
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero V
  let M := (⊤ : IntermediateField ℂ F)
  have le : L ≤ M := le_top
  have atM : ∀ x∈M, IsAlgebraic L x := fun x _ => alg x
  have all : ∀ x ∈ M, μ * D x / x ∈ V := by
    intro x _
    let P := IntermediateField.adjoin L {x}
    let N := P.restrictScalars ℂ
    have fin : FiniteOver N L := by
      refine ⟨fun y hy => P.algebraMap_mem ⟨y,hy⟩,fun y _ => alg y,P,rfl,?_⟩
      exact IntermediateField.finiteDimensional_adjoin (fun y _ => (alg y).isIntegral)
    exact finite_extension67 t inc tn small (Fast.as_member dt)
      (fun z hz => Fast.as_member (de z hz)) eq fin x (IntermediateField.mem_adjoin_simple_self L x)
  have zero := integral_alg75 con le atM (integral_rat75 con le inc tn small eq de all) all
  have m (x : F) : x ∈ M := IntermediateField.mem_top

  refine ⟨con,neg_ne_zero.mpr ns,V.toSubring.neg_mem mm,?_,?_,?_⟩
  · intro x
    rw [neg_mul,neg_div]
    exact V.toSubring.neg_mem (all x (m x))
  · intro x hx
    rw [neg_mul]
    simpa only [neg_zero] using (zero x (m x) hx).neg
  · intro x nx sx r rx
    rw [neg_mul,neg_div] at rx
    have b := rx.neg
    rw [neg_neg] at b
    have a := strictSlopeW1i le atM inc tn small eq de all zero dt (m x) nx sx b
    simpa only [neg_neg] using posIW1i a

theorem onVariable {w : F} (one : RankOne D w) (con : ConstantsIn V)
    (tn : t≠0) (small : Reduces V t 0)
    (base : w∈(IntermediateField.adjoin (⊥ : IntermediateField ℂ F) {t}).restrictScalars ℂ)
    (dt : Reduces V (μ*D t/t) 1) (ns : μ≠0) (mm : μ∈V) : LogPlace V D μ := by
  have a := dt.neg
  rw [←neg_div,←neg_mul] at a
  let P := (IntermediateField.adjoin (⊥ : IntermediateField ℂ F) {t}).restrictScalars ℂ
  have p := extension (μ:=-μ) (D:=D) (L:=P) con tn small rfl (one.alg P base) a
    (neg_ne_zero.mpr ns) (V.toSubring.neg_mem mm)
  rwa [neg_neg] at p

theorem finiteStart {w z : F} (one : RankOne D w) (con : ConstantsIn V)
    (nz : z≠0) (sz : Reduces V z 0) (mw : w∈V) :
    ∃ A : ℂ, Reduces V w (putConstant con A) := by
  letI : Algebra ℂ (ResidueField V) := (putConstant con).toAlgebra
  obtain ⟨u,p⟩ := datum _ mw
  have alg : IsAlgebraic ℂ u := by
    by_contra tr
    let L := IntermediateField.adjoin ℂ {w}
    have red (f : Polynomial ℂ) :
        Reduces V (Polynomial.aeval w f) (Polynomial.aeval u f) := by
      induction f using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add,map_add]
        exact hp.add hq
      | monomial i b =>
        rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
          Polynomial.aeval_X,Polynomial.aeval_X,Polynomial.aeval_C,Polynomial.aeval_C]
        exact (con.specialize b).mul (p.pow i)
    have inc : ∀ a ∈ L, a∈V := by
      intro a ha
      obtain ⟨v,d,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ (α:=w) a).mp ha
      by_cases nd : d=0
      · rw [nd,map_zero,div_zero]
        exact V.zero_mem
      have n : Polynomial.aeval u d≠0 := fun e => tr ⟨d,nd,e⟩
      exact as_member ((red v).div (red d) n)
    have mz := one.alg L (IntermediateField.mem_adjoin_simple_self ℂ w) z
    obtain ⟨n,nn,a,ha,na,_,u⟩ := algebraic_tie67 V nz mz
    have b := V.toSubring.mul_mem (inc _ ha) u
    rw [mul_inv,←mul_assoc,mul_inv_cancel₀ na,one_mul] at b
    have g := sz.pow n
    rw [zero_pow nn] at g
    have v := smallMul g b
    rw [mul_inv_cancel₀ (pow_ne_zero n nz)] at v
    exact zero_ne_one (v.unique (Reduces.one V))
  obtain ⟨A,hA⟩ := rootN1o alg
  exact ⟨A,hA.symm ▸ p⟩

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
