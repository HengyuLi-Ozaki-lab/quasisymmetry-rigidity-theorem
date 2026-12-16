import DiffW4m
import DrivenW4m
import CheckGW4m
import CheckHW4m
import CheckJW4m
import CheckJumpW4m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4m
open Drift4d Spectrum4j
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 lowQ lowJ chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}
theorem Rule.ascend (h : Rule R A d r s τ) (cl : ∀ x, Fil R A d 3 2 x → Fil R A d 3 2 (r*δ x)) {f : Form65} (hf : good131 f=true)
    (lo : Fil R A d 3 2 (f.eval τ)) : Fil R A d 3 2 ((nxt f).eval τ) := by
  have a := approximate h.pts.member h.law f hf
  have v := ((cl _ lo).mul h.scale).sub a
  change Fil _ _ _ _ _ (s*Drift4d.D r (f.eval τ)-(s*Drift4d.D r (f.eval τ)-(diff131 speeds f).eval τ)) at v
  rw [sub_sub_cancel] at v
  exact v.add (lo.mul (permitted h.pts.member shift (by decide +kernel)))

theorem Rule.reduce (h : Rule R A d r s τ) {x y z : Form65}
    (eq : exact133 (check3 x y z)=true)
    (lo : Fil R A d 3 2 (x.eval τ)) (vz : Fil R A d 3 2 (z.eval τ)) : Fil R A d 3 2 (y.eval τ) := by
  have e := exact_spec133 h.sq _ eq
  rw [check3,read_sub,read_sub] at e
  exact lo.chain (sub_eq_zero.mp e) vz


theorem Rule.cancel (h : Rule R A d r s τ) (eq : exact133 (sub lowQ cancellation)=true)
    (g : Fil R A d 3 2 (loG.eval τ)) (h₁ : Fil R A d 3 2 (loH.eval τ)) : Fil R A d 3 2 (lowQ.eval τ) := by
  have q := exact_spec133 h.sq _ eq
  rw [read_sub] at q
  rw [sub_eq_zero.mp q,cancellation,read_sub,read_sub]
  exact ((h₁.mul (permitted h.pts.member m0 (by decide +kernel))).sub (h.start.mul (permitted h.pts.member m1 (by decide +kernel)))).sub
    (g.mul (permitted h.pts.member m2 (by decide +kernel)))

theorem Rule.results (h : Rule R A d r s τ) (cl : ∀ x, Fil R A d 3 2 x → Fil R A d 3 2 (r*δ x)) :
    Fil R A d 3 2 (loG.eval τ) ∧ Fil R A d 3 2 (lowQ.eval τ) ∧ Fil R A d 3 2 (lowJ.eval τ) := by
  have g := h.reduce rowG (h.ascend cl (f:=loF) (by decide +kernel) h.start) (h.pts.check cutG gradecutG)
  have v := h.reduce rowH (h.ascend cl (f:=loG) (by decide +kernel) g) (h.pts.check cutH gradecutH)
  have q := h.cancel rowQ g v
  have j := h.reduce rowJ ((h.ascend cl (f:=lowQ) (by decide +kernel) q).add (q.mul (permitted h.pts.member shift (by decide +kernel)))) (h.pts.check cutJ gradecutJ)
  exact ⟨g,q,j⟩

theorem Rule.jump (h : Rule R A d r s τ)
    (eq : exact133 (check3 combination pair cutJump)=true)
    (g : Fil R A d 3 2 (loG.eval τ)) (q : Fil R A d 3 2 (lowQ.eval τ))
    (j : Fil R A d 3 2 (lowJ.eval τ)) :
    Fil R A d 3 2 ((τ 13)^4*candidate.eval τ+(τ 13)^5*lifted.eval τ) := by
  have p : Fil R A d 3 2 (combination.eval τ) := by
    rw [combination,read_sub,read_sub]
    change Fil _ _ _ _ _ (τ 13*(sub (.mul mdq lowJ) (.mul mdj lowQ)).eval τ-
      alpha.eval τ*loF.eval τ-beta.eval τ*loG.eval τ)
    rw [read_sub]
    have v := (j.mul (permitted h.pts.member mdq (by decide +kernel))).sub (q.mul (permitted h.pts.member mdj (by decide +kernel)))
    exact ((v.mul (h.pts.member 13 (by decide))).sub (h.start.mul (permitted h.pts.member alpha (by decide +kernel)))).sub
      (g.mul (permitted h.pts.member beta (by decide +kernel)))
  have u := h.reduce eq p (h.pts.check cutJump gradecutJump)
  rw [show (τ 13)^5=(τ 13)^4*τ 13 by ring,show (τ 13)^4=(τ 13*τ 13)*(τ 13*τ 13) by ring]
  exact u


theorem detected (c : Base139 O σ) (fr : FixedSlots σ) (mi : ∀ j, σ j∈M)
    (lim : Limits140 O σ) (sys : Drift4d.System O M r σ)
    (law : ∀ j, j < 16 → r*δ (σ j)=(drive131 j).eval σ) :
    let R := scaledRing σ
    ∃ u∈R, ∃ v∈R, (base σ)^4 * candidate.eval (chart σ) +
      (base σ)^5 * ((σ 9)^2*(σ 10)^2*v) = (σ 9)^3*(σ 10)^2*u := by
  have h := obtainRule c fr sys law
  have cl := scaledClosed c fr mi lim sys
  have t := scaledTable c fr mi lim sys
  obtain ⟨g,q,j⟩ := h.results (fun _ => filterClosed t sys.2.1 cl)
  obtain ⟨u,hu,eq⟩ := h.jump rowJump g q j
  obtain ⟨v,hv,hv₀⟩ := h.pts.check lifted gradelifted
  rw [chartE,hv₀] at eq
  exact ⟨u,hu,v,hv,eq⟩

end Face4m
end QSR.Integration.Ord.AxisField.Lower
