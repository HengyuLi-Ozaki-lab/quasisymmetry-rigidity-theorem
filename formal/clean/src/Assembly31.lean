import Differential31
import PrimitiveRate31
import Components31

/-! The derivative filtration and improved X primitive on the same physical data. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000
attribute [local instance] axisModule subModuleSelf subModuleBase

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

structure FourthBounds : Prop where
  angular : f.W 3 (δ f.ell)
  rate : ∀ {n : ℕ} {x : K}, f.W n x → f.W (n+1) (δ x)
  tangent : ∀ i, f.W 2 ((p h r).t i ())
  normal : ∀ i, f.W 3 ((p h r).u i ())
  tail : ∀ i, f.W 3 ((p h r).v i ())
  pure : f.W 3 ((p h r).h ())
  mixed : f.W 3 (Cubic.E δ (fr h r) (g h r) (p h r))
  endY : f.W 3 (Cubic.Y0 δ (fr h r) (g h r) (p h r))
  dM : f.W 4 (δ (δ (Cubic.M (fr h r) (p h r))))
  dE : f.W 4 (δ (Cubic.E δ (fr h r) (g h r) (p h r)))
  endX : f.W 4 (Cubic.X0 δ (fr h r) (g h r) (p h r))
  primitive : f.W 3 (primitiveX h r)
  derivative : f.W 3 (δ (primitiveX h r))

theorem fourth_bounds (rows : FieldRows h r) (mf : MeasuredFiber h f) : FourthBounds h r f := by
  have cf := coeff h r
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have dl := (measured_fourth h r f rows mf).2.2
  have lo := lower_bound h r f cf (quadratic h r f) ds
  have M := (bounds h r f rows mf).2.2.1
  have cub := cubic_rows h rows
  obtain ⟨t,w,v,e,y⟩ := components h r f cf lo ds dl
  have H := pure_bound h r f cf cub M e ds dl
  have x := lower_x h r f cf lo t w v H
  have dm := M.rate ds dl
  have dq := primitive_rate h r f cf cub (w 1) (v 0) x
  refine ⟨dl,fun hx => hx.rate ds dl,t,w,v,H,e,y,dm.rate ds dl,e.rate ds dl,?_,?_,dq⟩
  · have z := ((x.up (show 3 ≤ 4 by decide)).sub
      (Fiber.W.left (mul_mem cf.km cf.jm) ((v 0).rate ds dl))).sub (((w 1).rate ds dl).div cf.km)
    rwa [add_sub_cancel_right,add_sub_cancel_right] at z
  · exact (dm.add e).sub (Fiber.W.left cf.a (((w 1).div cf.km).add
      (Fiber.W.left (mul_mem cf.km cf.jm) (v 0))))

end QSR.Integration.Ord.AxisField.Third

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField
variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar}

def DifferentialFailure (Ω : Set V) (B : Target.Field) (p Ψ : Scalar) (u : Target.Field) :=
  ∃ (m : Mark Ω B Ψ) (r : Remaining) (h : Ready u m),
    m.Sections u p r ∧ FieldRows h r ∧ CubicRows h r ∧
    let A := Lead.system m.a m.b m.lam r
    Identification m r A ∧
    (∀ s, A.rowR (jet m s) = 0 ∧ A.rowH (jet m s) (top m s) = 0) ∧
    (∃! P, Seven h A P) ∧ ∃ f, MeasuredFiber h f ∧ Alternatives h f ∧ RadialBound h f ∧
      Third.Bounds h r f ∧ Third.FourthBounds h r f ∧
      ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m

theorem contracted_iff_differential :
    ContractedFailure Ω B p Ψ u ↔ DifferentialFailure Ω B p Ψ u := by
  constructor
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,Third.fourth_bounds h r f rows mf,af⟩
  · rintro ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,_,af⟩
    exact ⟨m,r,h,sec,rows,cub,idn,eq,per,f,mf,alts,rad,co,af⟩

theorem counterexample_iff_differential : (¬ QSR.Target.ConjectureA) ↔
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ DifferentialFailure Ω B p ψ u := by
  rw [counterexample_iff_contracted]
  simp only [contracted_iff_differential]

end QSR.Integration
