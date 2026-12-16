import LinesGh
import UpperGh


noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGh
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg FastGg.Taylor
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d U V J : ℂ}
theorem fourth (g : FastGf.Seven h r O w x t) (f : Run h O s w q Z Xv Tv)
    (ds : δ s/s= -X h) (obs : Observed O s q Z Xv Tv) :
    tiny4 O s (Xv 0-phase5.atK q s) ∧ tiny4 O s (Tv 0-phase10.atK q s) ∧
      tiny4 O s (Z-phase4.atK q s) := by
  by_contra n
  obtain ⟨a,b,c⟩ := f.gaps
  obtain ⟨p,d,U,V,J,r,dx,dt,dz,ne⟩ := lower g f ds a b c n
  have k := balance f r.toWeight obs dx dt dz
  exact ne (k.zero (as_member f.sm) r.hi r.lo r.low)

theorem fifthConflict (g : FastGf.Seven h r O w x t) (f : Run h O s w q Z Xv Tv)
    (ds : δ s/s= -X h) (obs : Observed O s q Z Xv Tv) : False := by
  obtain ⟨rx,rt,rz⟩ := fourth g f ds obs
  obtain ⟨p,U,V,J,a,m,dx,dt,dz⟩ := upperProbe g f rx rt rz
  exact (balance f a obs dx dt dz).impossible f.sn f.sm m
end QSR.Integration.Ord.AxisField.Lower.FastGh
