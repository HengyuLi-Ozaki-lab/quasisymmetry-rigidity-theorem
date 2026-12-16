import Modes80
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}



theorem dim80 (d : Cardinal.{0}) (bd : d ≤ 3) : d ≤ 1 ∨ d = 2 ∨ d=3 := by
  obtain ⟨n,rfl⟩ := Cardinal.lt_aleph0.mp
    (bd.trans_lt (by simpa using Cardinal.nat_lt_aleph0.{0} 3))
  have hn : n ≤ 3 := by exact_mod_cast bd
  interval_cases n <;> norm_num

def Selected80 (i : Fin 7) : Prop :=
  (i=0 ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 1) ∨
  (i=1 ∧ Algebra.trdeg ℂ (intrinsic h) = 2) ∨
  (Algebra.trdeg ℂ (intrinsic h) = 3 ∧
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v ∧
    (Reduces O (η / (k h)⁻¹^2) 0 → Vertical71 h O η ∧ Directions79 h O co η v) ∧
    (∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), z ∈ O) ∧
    η / (k h)⁻¹^2 ∈ O ∧ X h ≠ 0 ∧ (k h)^2/X h ∈ O ∧
    ∃ y : ResidueField O, y ≠ 0 ∧ Reduces O (η*δ (U h)) y ∧
      ((i=2 ∧ ¬ Reduces O (η / (k h)⁻¹^2) 0) ∨
       (Reduces O (η / (k h)⁻¹^2) 0 ∧ Fast80 h O co η v i)))

theorem select80 (bd : Algebra.trdeg ℂ (intrinsic h) ≤ 3)
    (split : Algebra.trdeg ℂ (intrinsic h) = 3 → Split79 h) :
    ∃ i : Fin 7, Selected80 h i := by
  rcases dim80 _ bd with small | two | rank
  · exact ⟨0,.inl ⟨rfl,small⟩⟩
  · exact ⟨1,.inr (.inl ⟨rfl,two⟩)⟩
  obtain ⟨O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,fast,base,bnd,nx,b,y,ny,hy⟩ := split rank
  by_cases sm : Reduces O (η / (k h)⁻¹^2) 0
  · letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    have hi : AlgebraicIndependent ℂ ![w,v] := ind
    have nv : v ≠ 0 := by
      have tr : Transcendental ℂ v := hi.transcendental 1
      intro e
      rw [e] at tr
      exact tr isAlgebraic_zero
    obtain ⟨i,fi⟩ := modes80 h co g nx nv hw (physical_W67 h base st) (fast sm).1 (fast sm).2
    exact ⟨i,.inr (.inr ⟨rank,O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,fast,base,bnd,nx,b,
      y,ny,hy,.inr ⟨sm,fi⟩⟩)⟩
  exact ⟨2,.inr (.inr ⟨rank,O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,fast,base,bnd,nx,b,
    y,ny,hy,.inl ⟨rfl,sm⟩⟩)⟩

end QSR.Integration.Ord.AxisField.Lower
