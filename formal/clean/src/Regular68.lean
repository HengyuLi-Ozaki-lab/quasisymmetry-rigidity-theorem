import Faces68
import Elim68
import Diff68
import Residue68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

theorem regular_impossible68 (rows : FieldRows h r) (co : ConstantsIn O)
    (small : Reduces O (k h)⁻¹ 0) {w v : ResidueField O}
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v])
    (ctrl : Controlled67 h O) (cg : checkFace68 6 5 24 originalG59 faceG68 = true) :
    ¬ (X h ∈ O ∧ δ (U h) ∈ O) := by
  rintro ⟨mx,mu⟩
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have hi : AlgebraicIndependent ℂ ![w,v] := ind
  have nv : v ≠ 0 := by
    intro z
    have tr : Transcendental ℂ v := hi.transcendental 1
    rw [z] at tr
    exact tr isAlgebraic_zero
  have reg : ∀ z ∈ intrinsic h, δ z / z ∈ O := by
    have cc := ctrl 1 O.one_mem (by simpa using mx) (by simpa using mu)
    simpa only [one_mul] using cc
  obtain ⟨_,_,jet⟩ := regular_xy68 h reg
  have datum (z : K) (m : z ∈ O) : ∃ a, Reduces O z a := ⟨_,Reduces.self (⟨z,m⟩ : O)⟩
  obtain ⟨x,hx⟩ := datum (X h) mx
  obtain ⟨y,hy⟩ := datum (y68 h) (jet 0).2
  obtain ⟨dx,hdx⟩ := datum (δ (X h)) (jet 1).1
  obtain ⟨dy,hdy⟩ := datum (δ (y68 h)) (jet 1).2
  obtain ⟨ddx,hddx⟩ := datum (δ (δ (X h))) (jet 2).1
  obtain ⟨ddy,hddy⟩ := datum (δ (δ (y68 h))) (jet 2).2
  obtain ⟨a,rr,g⟩ := faces68 h r rows co small reg hw hu hx hy hdx hdy hddx hddy nv cg
  obtain ⟨da,dda,dr⟩ := diff68 h co small reg hw hu hx hy hdx hdy hddy a rr
  apply elim68 ((m.a:ℂ)*(m.b:ℂ)) w v x y dx dy ddy hi
  all_goals rw [map_mul]
  · exact a
  · exact rr
  · exact da
  · exact dda
  · exact dr
  · exact g

def SingularPole68 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ (X h ∉ O ∨ δ (U h) ∉ O)

theorem singular_of_g68 (rows : FieldRows h r) (curv : CurvatureThree h)
    (cg : checkFace68 6 5 24 originalG59 faceG68 = true) : SingularPole68 h := by
  obtain ⟨O,co,w,v,sm,hw,hu,ct,ind⟩ := residue68 h curv
  exact ⟨O,co,w,v,sm,hw,hu,ct,ind,
    not_and_or.mp (regular_impossible68 h r rows co sm hw hu ind ct cg)⟩

end QSR.Integration.Ord.AxisField.Lower
