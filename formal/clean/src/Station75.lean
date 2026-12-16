import Limit74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

/-- The scaled derivative vanishes on the coefficient field modulo the
maximal ideal if it vanishes on U. The shear rate itself is integral. -/
theorem base_station75 {η : K}
    (base : ∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), z ∈ O)
    (st : Reduces O (k h)⁻¹ 0) (tiny : Reduces O η 0) (du : Reduces O (η*δ (U h)) 0) :
    ∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), Reduces O (η*δ z) 0 := by
  have zeroMul {x y : K} (mx : x ∈ O) (sy : Reduces O y 0) : Reduces O (x*y) 0 := by
    simpa only [mul_zero] using (Reduces.self (⟨x,mx⟩ : O)).mul sy
  intro z hz
  refine IntermediateField.adjoin_induction ℂ (p:=fun x _ => Reduces O (η*δ x) 0)
    ?_ ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · change Reduces O (η*δ (W h)) 0
      rw [mul_comm]
      exact zeroMul (physical_W67 h base st) tiny
    · exact du
  · intro a
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  · intro x y _ _ dx dy
    rw [Derivation.map_add,mul_add]
    simpa only [zero_add] using dx.add dy
  · intro x ex dx
    have n := zeroMul (O.pow_mem (base _ (inv_mem ex)) 2) dx
    rw [show η*δ (x⁻¹) = -(x⁻¹^2*(η*δ x)) by
      rw [Derivation.leibniz_inv,smul_eq_mul]
      ring]
    simpa only [neg_zero] using n.neg
  · intro x y ex ey dx dy
    rw [show η*δ (x*y) = x*(η*δ y) + y*(η*δ x) by
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      ring]
    simpa only [zero_add] using (zeroMul (base _ ex) dy).add (zeroMul (base _ ey) dx)

def Station75 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v ∧
    (Reduces O (η / (k h)⁻¹^2) 0 → Vertical71 h O η) ∧ η / (k h)⁻¹^2 ∈ O ∧
    (∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), z ∈ O) ∧
    (Reduces O (η*δ (U h)) 0 →
      ∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), Reduces O (η*δ z) 0)

/-- Keep the embedding of E into the valuation ring while applying
all pole tests at the chosen place. -/
theorem measured_station75 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : Station75 h := by
  obtain ⟨O,base,_,st,ctrl,free⟩ := measured_pole67 h r rows f mf rank
  let E := IntermediateField.adjoin ℂ (Set.range ![W h,U h])
  let co : ConstantsIn O := fun c => base _ (E.algebraMap_mem c)
  let a : Fin 2 → E := fun i => ⟨![W h,U h] i,
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)⟩
  have hi : AlgebraicIndependent ℂ a := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    apply free p
    change reduceBase base (MvPolynomial.aeval a p) = 0
    rw [hp,map_zero]
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let φ : E →ₐ[ℂ] ResidueField O := { reduceBase base with commutes' := fun _ => rfl }
  have hw : Reduces O (W h) (φ (a 0)) := ⟨restrictBase base (a 0),rfl,rfl⟩
  have hu : Reduces O (U h) (φ (a 1)) := ⟨restrictBase base (a 1),rfl,rfl⟩
  have ind : AlgebraicIndependent ℂ ![φ (a 0),φ (a 1)] := by
    have eq : φ ∘ a = ![φ (a 0),φ (a 1)] := by
      funext i
      fin_cases i <;> rfl
    exact eq ▸ hi.map' (f:=φ) φ.injective
  have bad := regular_impossible68 h r rows co st hw hu ind ctrl rowG68
  obtain ⟨η,g⟩ := tangent69 h ctrl (not_and_or.mp bad)
  have nw : φ (a 0) ≠ 0 := ind.ne_zero 0
  have nv : φ (a 1) ≠ 0 := ind.ne_zero 1
  have slow : Reduces O ((k h)⁻¹^2/η) 0 → Slow72 h O η ∧ Narrow73 h O η := by
    intro sm
    have s := system72 h r rows co st g hw hu nv sm
    exact ⟨s,narrow73 h r rows co st g hw hu nw nv s sm⟩
  have bounded : η / (k h)⁻¹^2 ∈ O := by
    by_contra pole
    obtain ⟨z,one,_,hz⟩ := pole_inverse pole
    have eq := eq_inv_of_mul_eq_one_left one
    rw [inv_div] at eq
    exact no_slow74 h r rows co st g hw hu ind slow ⟨z,eq,hz⟩
  exact ⟨O,co,_,_,η,st,hw,hu,ctrl,ind,g,edge70 h r co st g hw hu rows (.inl bounded),
    vertical71 h r rows co st g hw hu,bounded,base,base_station75 h base st g.tiny⟩

end QSR.Integration.Ord.AxisField.Lower

