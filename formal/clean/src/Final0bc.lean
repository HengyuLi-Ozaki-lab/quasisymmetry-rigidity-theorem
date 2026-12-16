import Regular0bc
import Taylor0bc
import Enhanced0bc
import PhysicalJ0bc
import PhysicalSweep0bc
import PhysicalThree0bc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

open Taylor0av (labels)
variable {co : ConstantsIn O} {w x t : ResidueField O}
variable {a b d : ℕ→ResidueField O}

theorem Table.read (g : Table h O a b d) (c : Site h O co w x t)
    (r : Remaining) {v : Term55} (poly : isRing v=true)
    (zero : pval (pull (symbolW0q h r)) v=0) :
    Taylor0av.series (chart (labels m r co) a b d) v=0 :=
  (Taylor0av.series_jet co (g.grid c r) v poly).null co zero

theorem Table.enhance (g : Table h O a b d) (c : Site h O co w x t)
    (r : Remaining) (rows : FieldRows h r) : Enhanced (labels m r co) a b d := by
  have hw := g.W.head.unique c.shear
  have hx := g.X.head.unique c.rx
  exact ⟨⟨naLabel m r co, nbLabel m r co,hw.symm ▸ c.nw,
    hw.symm ▸ sqLabel r c, by rw [hx,hw]; exact c.hx,g.shear c r,
    g.read c r polynomialR (physicalR r rows),
    g.read c r polynomialH (physicalH r rows),
    g.read c r polynomialJ (physicalJ r rows)⟩,
    g.read c r polynomialThree (physicalThree r rows),
    g.read c r polynomialSweep (physicalSweep r rows)⟩

theorem start (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (pr : Bound0y.Result h r O co) (d : Bound0y.diff m r=1) :
    ∃ w x t, Enhanced (labels m r co) w x t := by
  obtain ⟨w,x,t,c⟩ := scene r co pr d
  obtain ⟨w0,x0,t0⟩ := regular r rows c
  obtain ⟨a,wa⟩ := Taylor0av.pick co w0
  obtain ⟨b,xb⟩ := Taylor0av.pick co x0
  obtain ⟨d,td⟩ := Taylor0av.pick co t0
  have g : Table h O a b d := ⟨wa,xb,td⟩
  exact ⟨a,b,d,g.enhance c r rows⟩

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
