import Null75
import Slope75
import Algebraic75
import Station75
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def FrozenRate75 (O : ValuationSubring K) (co : ConstantsIn O) (η : K)
    (b v : ResidueField O) : Prop :=
  b ≠ 0 ∧ η * X h = 1 ∧ Still75 h O η ∧ Reduces O (δ η) (-2) ∧
    b^2*v^2+(putConstant co (m.a:ℂ))^2=0 ∧
    ∀ z ∈ intrinsic h, z ≠ 0 → z ∈ O → ∀ y : ResidueField O,
      Reduces O (η*δ z/z) y → ∃ n j : ℕ, n ≠ 0 ∧ (n:ResidueField O)*y = -j

def Restricted75 : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
    Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧ Controlled67 h O ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Edge70 h O co η v ∧
    (Reduces O (η / (k h)⁻¹^2) 0 → Vertical71 h O η) ∧
    (∀ z ∈ IntermediateField.adjoin ℂ (Set.range ![W h,U h]), z ∈ O) ∧
    ∃ b : ResidueField O, Reduces O (η / (k h)⁻¹^2) b ∧
      (Reduces O (η*δ (U h)) 0 → FrozenRate75 h O co η b v)

theorem measured_restricted75 (rows : FieldRows h r)
    (f : Fiber δ (k h) (j h)) (mf : MeasuredFiber h f)
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3) : Restricted75 h := by
  obtain ⟨O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,fast,bounded,base,still⟩ :=
    measured_station75 h r rows f mf rank
  have fin : FiniteOver (intrinsic h) (Coefficients h) := (curvature_three h r rows f mf rank).2.2
  have br : ∃ b : ResidueField O, Reduces O (η / (k h)⁻¹^2) b :=
    ⟨_,Reduces.self (⟨_,bounded⟩ : O)⟩
  obtain ⟨b,hb⟩ := br
  refine ⟨O,co,w,v,η,st,hw,hu,ctrl,ind,g,edge,fast,base,b,hb,fun du => ?_⟩
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have hi : AlgebraicIndependent ℂ ![w,v] := ind
  have nv : v ≠ 0 := by
    have tr : Transcendental ℂ v := hi.transcendental 1
    intro e
    rw [e] at tr
    exact tr isAlgebraic_zero
  have p : η*X h = 1 := (g.pivot.resolve_right (by
    rintro ⟨_,q⟩
    rw [q] at du
    exact zero_ne_one (du.unique (Reduces.one O)))).2
  have nb : b ≠ 0 := by
    rintro rfl
    have q := (fast hb).1
    rw [p] at q
    exact zero_ne_one (q.unique (Reduces.one O))
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have rat := integral_rat75 co fin.1 base (inv_ne_zero nk) st (physical_eq67 h) (still du) g.log
  have all : Still75 h O η := integral_alg75 co fin.1 fin.2.1 rat g.log
  obtain ⟨d,q⟩ := null75 h r rows co st g hw hu nv hb nb all p du
  have dt : Reduces O (η*δ ((k h)⁻¹)/(k h)⁻¹) (-1) := by
    have e : η*δ ((k h)⁻¹)/(k h)⁻¹ = -(η*X h) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,X]
      field_simp
      ring
    rw [e,p]
    exact (Reduces.one O).neg
  refine ⟨nb,p,all,d,q,fun _ hz nz iz _ => ?_⟩
  exact slope75 fin.1 fin.2.1 base (inv_ne_zero nk) st (physical_eq67 h) (still du)
    g.log all dt hz nz iz

end QSR.Integration.Ord.AxisField.Lower
