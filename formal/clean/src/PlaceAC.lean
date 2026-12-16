import ActualAC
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
namespace SmallAC
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] {V : ValuationSubring F}
    {L : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}

theorem extension_log (con : ConstantsIn V) (tn : t ≠ 0)
    (small : Reduces V t 0) (eq : L = (IntermediateField.adjoin
      (⊥ : IntermediateField ℂ F) {t}).restrictScalars ℂ)
    (alg : ∀ x : F, IsAlgebraic L x) (dt : Reduces V (μ*D t/t) (-1)) :
    (∀ x : F, x∈V → Reduces V (μ*D x) 0) ∧
    (∀ x : F, x≠0 → ∃ r : ℝ, Reduces V (μ*D x/x) (putConstant con (r:ℂ))) := by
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
  have part (x : F) (nx : x≠0) (ix : x∈V) :
      ∃ r : ℝ, Reduces V (μ*D x/x) (putConstant con (r:ℂ)) := by
    let a : V := ⟨_,all _ (m x)⟩
    have r : Reduces V (μ*D x/x) (residue V a) := Reduces.self a
    obtain ⟨n,j,nn,b⟩ := slope75 le atM inc tn small eq de all zero dt (m x) nx ix r
    refine ⟨-(j:ℝ)/n,?_⟩
    rw [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_natCast,Complex.ofReal_natCast,
      map_div₀,map_neg,map_natCast,map_natCast,←b,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr nn)]
    exact r
  refine ⟨fun x => zero _ (m x),?_⟩
  intro x nx
  by_cases ix : x∈V
  · exact part x nx ix
  have iu : x⁻¹ ∈ V := (V.mem_or_inv_mem x).resolve_left ix
  obtain ⟨r,pr⟩ := part _ (inv_ne_zero nx) iu
  refine ⟨-r,?_⟩
  rw [Complex.ofReal_neg,map_neg]
  have e : -(μ*D x⁻¹/x⁻¹) = μ*D x/x := by
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    <;> ring
  rw [←e]
  exact pr.neg

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
