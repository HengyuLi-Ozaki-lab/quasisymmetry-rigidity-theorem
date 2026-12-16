import Affine29
import Bound29
import Curls29
import First29
import Assembly28

/-! All coefficients are evaluated at the same calibrated mark. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {r : Remaining}

def CubicRows (r : Remaining) : Prop :=
  let c := domainParams h r
  let fr := frame c
  let g := (completeLayers c).three (jet2 fr (completeLayers c))
  let p := solve fr g
  3*fr.a*fr.k ()*p.h () = δ (Cubic.M fr p) + Cubic.E δ fr g p ∧
    (δ (δ (Cubic.M fr p)) + δ (Cubic.E δ fr g p))/fr.a + Cubic.X0 δ fr g p = 0 ∧
    δ (Cubic.Y fr p) + Cubic.Y0 δ fr g p = 0

theorem cubic_rows (rows : FieldRows h r) : CubicRows h r := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let c := domainParams h r
  let fr := frame c
  let g := (completeLayers c).three (jet2 fr (completeLayers c))
  have hk : fr.k () ≠ 0 := inc_ne (curvature_nonzero h)
  have ha : fr.a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have da : δ fr.a = 0 := δ.map_algebraMap (m.a:ℂ)
  obtain ⟨a,x,y⟩ := Cubic.rows δ fr g (fun _ => rfl) hk ha da
  exact ⟨a,x.symm.trans (rows.2.2.1 ()),y.symm.trans (rows.2.1 ())⟩

variable {f : Fiber δ (inc (curvature h)) (inc (shear h))}

theorem measured_weight (idn : Identification m r (Lead.system m.a m.b m.lam r))
    (eq : ∀ s, (Lead.system m.a m.b m.lam r).rowR (jet m s) = 0)
    (mf : MeasuredFiber h f) : f.W 1 (δ f.s) := by
  obtain ⟨red,a,mem,ha⟩ := weight_low h (Lead.par m r) m.a_ne f f.first_weight
  obtain ⟨z,lead,rate⟩ := measured_total h idn eq mf red
  apply f.radial_weight lead
  rw [rate a ha]
  exact mem.neg

theorem measured_affine (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    ∃ a b c : K, a ∈ L h 1 ∧ b ∈ L h 1 ∧ c ∈ L h 1 ∧ δ f.s = a+b*f.s+c*f.m := by
  have eq := Lead.necessary h ((rows_iff_field h r).mpr rows)
  exact (measured_weight h (Lead.identify h r) (fun s => (eq s).1) mf).affine

end QSR.Integration.Ord.AxisField
