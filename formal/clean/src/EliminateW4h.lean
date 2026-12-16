import RowsW4h
import DrivenW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

variable {O : ValuationSubring K} {τ : ℕ → K} {M : IntermediateField ℂ K} {A r s : K}

theorem formMem (m : ∀ j, τ j ∈ M) (f : Form65) : f.eval τ ∈ M := by
  induction f with
  | lit z => exact intCast_mem M z
  | atom j => exact m j
  | add _ _ a b => exact add_mem a b
  | mul _ _ a b => exact mul_mem a b

theorem Law.ascend (h : Law O A r s τ) (c : Transport4c.Clock O M r)
    (m : ∀ j, τ j ∈ M) {f : Form65} (hf : good131 f=true)
    (lo : At O A 3 (f.eval τ)) : At O A 3 ((up f).eval τ) := by
  have a := approximate h.pts.mem h.flow1 f hf
  have v := ((lo.rate c (formMem m f)).mul h.scale).sub a
  rw [sub_sub_cancel] at v
  exact v.add (lo.mul (member131 h.pts.mem shift))

theorem Law.reduce (h : Law O A r s τ) {x y z : Form65}
    (eq : exact133 (check3 x y z)=true)
    (lo : At O A 3 (x.eval τ)) (vz : At O A 3 (z.eval τ)) : At O A 3 (y.eval τ) := by
  have e := exact_spec133 h.sq _ eq
  rw [check3,read_sub,read_sub] at e
  exact lo.chain (sub_eq_zero.mp e) vz


theorem errorG (p : Marked O A τ) : At O A 3 (cutG.eval τ) := by
  apply At.four (k:=2) p
  all_goals apply At.four (k:=1) p
  all_goals apply At.four (k:=0) p
  all_goals exact At.base p.mem _

theorem errorH (p : Marked O A τ) : At O A 3 (cutH.eval τ) := by
  apply At.four (k:=2) p
  all_goals apply At.four (k:=1) p
  all_goals apply At.four (k:=0) p
  all_goals exact At.base p.mem _

theorem errorJ (p : Marked O A τ) : At O A 3 (cutJ.eval τ) := by
  apply At.four (k:=2) p
  all_goals apply At.four (k:=1) p
  all_goals apply At.four (k:=0) p
  all_goals exact At.base p.mem _

theorem Law.cancel (h : Law O A r s τ) (eq : exact133 (sub lowQ rowQ)=true)
    (g : At O A 3 (lowG.eval τ)) (h₁ : At O A 3 (lowH.eval τ)) : At O A 3 (lowQ.eval τ) := by
  have q := exact_spec133 h.sq _ eq
  rw [read_sub] at q
  rw [sub_eq_zero.mp q,rowQ,read_sub,read_sub]
  exact ((h₁.mul (member131 h.pts.mem m0)).sub (h.start.mul (member131 h.pts.mem m1))).sub
    (g.mul (member131 h.pts.mem m2))

end Face4h
end QSR.Integration.Ord.AxisField.Lower

