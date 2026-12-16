import Witness176
import Final0ai
import ConcludeSte
import CombinedTH

noncomputable section
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 42000000
set_option maxRecDepth 80000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {m : Mark Ω B ψ}
variable {h : Ready u m} {r : Remaining} {O : ValuationSubring K}

def Extra177 (h : Ready u m) : Prop :=
  ∃ O : ValuationSubring K, ConstantsIn O ∧ Third.k h∈O ∧ mass h∉O

def Double177 (h : Ready u m) : Prop :=
  ∃ O : ValuationSubring K, ∃ co : ConstantsIn O, Reduces O (Third.k h) 0 ∧ Z₀ h∉O ∧
    ∃ f y, Cone0ag.Flow h O f y ∧ f≠0 ∧ f^2= -4*putConstant co (m.a:ℂ)^2 ∧ y=f/2

def WeakLaw177 (h : Ready u m) (r : Remaining) : Prop :=
  CommonTH.residue m r ≠ 0 ∧
  ∃ c : ℝ, δ (U₀ h)+2*mass h-U₀ h^2/realInclusion (CommonTH.residue m r) = realInclusion c

structure Data177 (h : Ready u m) (p : Scalar) (r : Remaining) : Prop extends Data176 h p r where
  units : ∀ O : ValuationSubring K, ConstantsIn O → Third.k h∈O → (Third.k h)⁻¹∈O →
    mass h∈O → X h∈O ∧ torque h∈O ∧ δ (U₀ h)∈O ∧ Z₀ h∈O
  atZero : ∀ O : ValuationSubring K, ∀ co : ConstantsIn O, Reduces O (Third.k h) 0 →
    Z₀ h∈O ∨ ∃ f y, Cone0ag.Flow h O f y ∧ f≠0 ∧ f^2= -4*putConstant co (m.a:ℂ)^2 ∧ y=f/2
  weakLaw : Weak175 h r → WeakLaw177 h r

theorem Data176.lift177 (d : Data176 h p r) : Data177 h p r := by
  obtain ⟨P,e⟩ := d.system.exists
  obtain ⟨g,gen⟩ := Time0t.generator h e.closed
  refine ⟨d,?_,fun _ co => Fiber0ah.finite_zero gen d.rank.le r d.rows co,?_⟩
  · intro J co ik iu im
    obtain ⟨κ,rk⟩ := StationaryStrong.datum ik
    have nk : Third.k h≠0 := inc_ne (curvature_nonzero h)
    have nz : κ≠0 := fun z => (small_iff nk).mp (z ▸ rk) iu
    obtain ⟨mx,mt,md⟩ := CommonTG.atUnit r d.rows e.closed d.rank.le co rk nz im
    refine ⟨mx,mt,md,?_⟩
    rw [Z₀,K₀,U₀,div_eq_mul_inv,←inv_pow]
    exact J.toSubring.mul_mem (J.toSubring.add_mem (J.pow_mem im 2)
      (J.pow_mem (StationaryStrong.regular co m.a) 2)) (J.pow_mem iu 2)
  intro weak
  obtain ⟨J,co,out⟩ := place_over_field ℂ d.tk
  exact CommonTH.combined r d.rows d.ends d.modes e.closed d.rank.le ⟨J,(weak.2.2 J co out).1⟩

theorem rate177 (co : ConstantsIn O) (mU : δ (U₀ h)∈O) : δ (StationaryStrong.sqU h)∈O := by
  have eq : δ (StationaryStrong.sqU h)=2*δ (U₀ h)*(q68 h)⁻¹ := by
    rw [StationaryStrong.sqU,div_eq_mul_inv]
    simp only [Derivation.leibniz,Derivation.leibniz_inv,StationaryStrong.d₂ 2,qzero,smul_eq_mul]
    ring
  rw [eq]
  exact O.toSubring.mul_mem (O.toSubring.mul_mem (StationaryStrong.numeral co 2) mU)
    (StationaryStrong.ci h co)

theorem Data177.mild (d : Data177 h p r) (v : ¬Extra177 h) (z : ¬Double177 h) :
    StationaryStrong.Flat.MildAt h := by
  intro J co ik
  by_cases iu : (Third.k h)⁻¹∈J
  · have im : mass h∈J := by
      by_contra out
      exact v ⟨J,co,ik,out⟩
    obtain ⟨_,mt,md,sz⟩ := d.units J co ik iu im
    exact ⟨sz,rate177 co md,fun _ => mt⟩
  have nk : Third.k h≠0 := inc_ne (curvature_nonzero h)
  have sk := (small_iff nk).mpr iu
  refine ⟨?_,rate177 co (d.zeroSlope J co sk),fun i => False.elim (iu i)⟩
  by_contra out
  exact z ⟨J,co,sk,out,(d.atZero J co sk).resolve_left out⟩

theorem Data177.allStrongObstruction (d : Data177 h p r) (a : TraceGa.AllStrong h) :
    (Extra177 h ∧ Bound0y.tag m r=74/19) ∨ Double177 h := by
  by_cases e : Extra177 h
  · obtain ⟨J,co,ik,y⟩ := e
    exact .inl ⟨⟨J,co,ik,y⟩,d.extra J co ik y⟩
  right
  by_contra z
  exact StationaryStrong.Flat.exclude d.rows d.ends d.tk d.ty a (d.mild e z)

theorem witness177 (w : Witness80 0) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Data177 h p r ∧ Split175 h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,d,q⟩ := witness176 w
  exact ⟨Ω,B,p,ψ,u,m,r,h,d.lift177,q⟩
end QSR.Integration
