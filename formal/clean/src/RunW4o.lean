import DrivenW4o
import CheckGW4o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4o
open Drift4d Spectrum4j
open Face4m (raw Fil Marks enough outside localTag permitted before afterMap)
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}
theorem Rule.ascend (h : Rule R A d r s τ) (cl : ∀ x, Fil R A d 3 3 x → Fil R A d 3 3 (r*δ x)) {f : Form65} (hf : good131 f=true)
    (lo : Fil R A d 3 3 (f.eval τ)) : Fil R A d 3 3 ((nxt f).eval τ) := by
  have a := approximate h.pts.member h.law f hf
  have v := ((cl _ lo).mul h.scale).sub a
  change Fil _ _ _ _ _ (s*Drift4d.D r (f.eval τ)-(s*Drift4d.D r (f.eval τ)-(diff131 speeds f).eval τ)) at v
  rw [sub_sub_cancel] at v
  exact v.add (lo.mul (permitted h.pts.member shift (by decide +kernel)))

theorem Rule.reduce (h : Rule R A d r s τ) {x y z : Form65}
    (eq : exact133 (check3 x y z)=true)
    (lo : Fil R A d 3 3 (x.eval τ)) (vz : Fil R A d 3 3 (z.eval τ)) : Fil R A d 3 3 (y.eval τ) := by
  have e := exact_spec133 h.sq _ eq
  rw [check3,read_sub,read_sub] at e
  exact lo.chain (sub_eq_zero.mp e) vz


theorem Rule.cancel (h : Rule R A d r s τ) (eq : exact133 (sub lowQ cancellation)=true)
    (g : Fil R A d 3 3 (loG.eval τ)) (h₁ : Fil R A d 3 3 (loH.eval τ)) : Fil R A d 3 3 (lowQ.eval τ) := by
  have q := exact_spec133 h.sq _ eq
  rw [read_sub] at q
  rw [sub_eq_zero.mp q,cancellation,read_sub,read_sub]
  exact ((h₁.mul (permitted h.pts.member m0 (by decide +kernel))).sub (h.start.mul (permitted h.pts.member m1 (by decide +kernel)))).sub
    (g.mul (permitted h.pts.member m2 (by decide +kernel)))

def Checks : Prop :=
  exact133 (check3 (nxt loG) loH cutH) = true ∧
  exact133 (check3 (.add (nxt lowQ) (.mul shift lowQ)) lowJ cutJ) = true ∧
  exact133 (sub lowQ cancellation) = true

theorem Rule.results (checks : Checks) (h : Rule R A d r s τ) (cl : ∀ x, Fil R A d 3 3 x → Fil R A d 3 3 (r*δ x)) :
    Fil R A d 3 3 (loG.eval τ) ∧ Fil R A d 3 3 (lowQ.eval τ) ∧ Fil R A d 3 3 (lowJ.eval τ) := by
  obtain ⟨rowH,rowJ,rowQ⟩ := checks
  have g := h.reduce rowG (h.ascend cl (f:=loF) (by decide +kernel) h.start) (h.pts.check cutG gradecutG)
  have v := h.reduce rowH (h.ascend cl (f:=loG) (by decide +kernel) g) (h.pts.check cutH gradecutH)
  have q := h.cancel rowQ g v
  have j := h.reduce rowJ ((h.ascend cl (f:=lowQ) (by decide +kernel) q).add (q.mul (permitted h.pts.member shift (by decide +kernel)))) (h.pts.check cutJ gradecutJ)
  exact ⟨g,q,j⟩


end Face4o
end QSR.Integration.Ord.AxisField.Lower
