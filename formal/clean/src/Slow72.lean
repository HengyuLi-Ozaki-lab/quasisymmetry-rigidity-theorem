import Value72
import Check72
import Vertical71
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

def Slow72 (O : ValuationSubring K) (η : K) :=
  ∃ x y d e : ResidueField O,
    Reduces O (η*X h) x ∧ Reduces O (η*y68 h) y ∧
    Reduces O (η^2*δ (X h)) d ∧ Reduces O (η^2*δ (y68 h)) e ∧
    (x ≠ 0 ∨ y ≠ 0) ∧ d=4*x^2-6*x*y+8*y^2 ∧ e=2*x*y-2*y^2

theorem system72 (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w v : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nv : v ≠ 0) (sm : Reduces O ((k h)⁻¹^2/η) 0) :
    Slow72 h O η := by
  have datum (z : K) (m : z ∈ O) : ∃ a, Reduces O z a := ⟨_,Reduces.self (⟨z,m⟩ : O)⟩
  obtain ⟨my,md,me,mf⟩ := xy70 h g
  obtain ⟨x,hx⟩ := datum _ g.x
  obtain ⟨y,hy⟩ := datum _ my
  obtain ⟨d,hd⟩ := datum _ md
  obtain ⟨e,he⟩ := datum _ me
  obtain ⟨f,hf⟩ := datum _ mf
  refine ⟨x,y,d,e,hx,hy,hd,he,nonzero70 h co g hu hx hy,
    transfer72 h r co st g hw hu hx hy hd he hf rows sm nv identity72,?_⟩
  have o : Reduces O (η/η) 1 := by rw [div_self g.ne];exact Reduces.one O
  have rr := transfer70 h r co st g hw hu hx hy hd he hf rows g.ne sm o
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_mul,add_zero,one_pow,one_mul] at rr
  have p := (mul_eq_zero.mp rr).resolve_left (pow_ne_zero _ nv)
  linear_combination p

def Ends72 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v ∧
    (Reduces O (η / (k h)⁻¹^2) 0 → Vertical71 h O η) ∧
    (Reduces O ((k h)⁻¹^2 / η) 0 → Slow72 h O η)

theorem measured_ends72 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : Ends72 h := by
  obtain ⟨O,co,w,v,η,st,hw,hu,c,i,g,eq,fast⟩ := measured_constraint71 h r rows f mf rank
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have hi : AlgebraicIndependent ℂ ![w,v] := i
  have nv : v ≠ 0 := by
    intro z
    have tr : Transcendental ℂ v := hi.transcendental 1
    rw [z] at tr
    exact tr isAlgebraic_zero
  exact ⟨O,co,w,v,η,st,hw,hu,c,i,g,eq,fast,system72 h r rows co st g hw hu nv⟩

end QSR.Integration.Ord.AxisField.Lower
