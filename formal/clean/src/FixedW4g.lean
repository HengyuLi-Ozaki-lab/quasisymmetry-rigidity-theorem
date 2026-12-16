import MoveW4g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η r : K}

theorem fixed79 (rank : Algebra.trdeg ℂ (intrinsic h) = 3)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w x t : ResidueField O} (dw : Pair74 h O η 1 w 0)
    (dx : Pair74 h O η 1 x 0) (dt : Pair74 h O η 1 t 1) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    ¬AlgebraicIndependent ℂ ![w,x] := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  obtain ⟨L,D,mem,pair⟩ := residue_D79 h co g
  have lift {x d : ResidueField O} (p : Pair74 h O η 1 x d) :
      ∃ a : L, (a:ResidueField O)=x ∧ (D a:ResidueField O)=d := by
    have mx : x ∈ L := by
      obtain ⟨y,my,q,_⟩ := p
      rw [one_mul] at q
      exact (mem x).mpr ⟨y,my,q⟩
    exact ⟨⟨x,mx⟩,rfl,Pair74.unique79 g (pair ⟨x,mx⟩) p⟩
  obtain ⟨W,rfl,wd⟩ := lift dw
  obtain ⟨X,rfl,xd⟩ := lift dx
  obtain ⟨T,rfl,td⟩ := lift dt
  intro ind
  have eq : L.val ∘ ![W,X] = ![(W:ResidueField O),(X:ResidueField O)] := by
    funext i
    fin_cases i <;> rfl
  have base : AlgebraicIndependent ℂ (L.val ∘ ![W,X]) := eq.symm ▸ ind
  have independent := movingIndependent D (base.of_comp L.val)
    (Subtype.ext wd) (Subtype.ext xd) (show D T=1 from Subtype.ext td)
  have bound := residue_rank79 co (show k h ∈ intrinsic h from (intrinsic_jets h 0).1)
    (inc_ne (curvature_nonzero h)) st (L.val ∘ ![W,X,T])
    (fun i => (mem _).mp ((![W,X,T] i : L).property))
    (independent.map' (f:=L.val) L.val.injective)
  rw [rank] at bound
  norm_num at bound

noncomputable def Fixed (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r : K) (co : ConstantsIn O) (w : ResidueField O) : Prop :=
  ∀ x : K, Steady O M r x → ∀ z, Reduces O x z →
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     ¬AlgebraicIndependent ℂ ![w,z])

theorem fixed (rank : Algebra.trdeg ℂ (intrinsic h) = 3)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w d t : ResidueField O} (scale : Reduces O (η/r) d) (nr : r ≠ 0)
    (sw : Steady O (intrinsic h) r (W h)) (hw : Reduces O (W h) w)
    (ht : Reduces O (U h) t) (vert : Vertical71 h O η) :
    Fixed O (intrinsic h) r co w := by
  have p {z : K} {v : ResidueField O} (b : Steady O (intrinsic h) r z) (hz : Reduces O z v) :
      Pair74 h O η 1 v 0 := by
    refine ⟨z,b.mem,by rw [one_mul];exact hz,?_⟩
    have u : Reduces O (η/r*(r*δ z)) (d*0) := scale.mul b.der
    rwa [←mul_assoc,div_mul_cancel₀ _ nr,mul_zero,← one_mul η] at u
  have dt : Pair74 h O η 1 t 1 := by
    refine ⟨U h,?_,by rw [one_mul];exact ht,?_⟩
    · exact (show L h 1 ≤ intrinsic h from layer_le δ _ _ (fun i _ => seeds δ _ _ i))
        (first_coords h).2.2.1
    · rw [one_mul,vert.2.2.1]
      exact Reduces.one O
  exact fun _ a _ q => fixed79 h rank co st g (p sw hw) (p a q) dt

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

