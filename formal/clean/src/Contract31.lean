import Base31
import DRat31

/-! The directional derivatives of projected functions are pulled back
from the lower jet space. All coefficients remain the ones used by A6. -/
noncomputable section
namespace QSR.Integration.Ord.JetWeight
open QSR.Target QSR.LocalJet Lead
open scoped ContDiff
set_option maxHeartbeats 1200000

theorem low_dif {n : ℕ} {g : Low → ℝ} (rg : Rat n (fun x => g x.1))
    (dg : ∀ y, k y ≠ 0 → DifferentiableAt ℝ g y)
    {w : Jet → Jet} (hw : Vector w) :
    Rat (n+1) (fun x => fderiv ℝ g x.1 (w x).1) := by
  apply (rg.dif hw).congr
  intro x hx
  have pr : HasFDerivAt (fun t : Jet => t.1) (ContinuousLinearMap.fst ℝ Low Pair) x :=
    hasFDerivAt_fst
  have hm := (dg x.1 hx).hasFDerivAt.comp x pr
  rw [Function.comp_def] at hm
  rw [hm.fderiv]
  rfl

theorem shiftVector : Vector (fun t => (shift t.1,(0 : Pair))) :=
  ⟨Rat.d.up (by decide),Rat.e.up (by decide),Rat.i,Rat.f,
    Rat.fixed 0,Rat.fixed 0,Rat.fixed 0,Rat.fixed 0⟩

theorem rat_lowR {c : Coeff} (ha : c.a ≠ 0) : Rat 2 (fun t => lowR c t.1) :=
  ((rat_remainder c).up (m:=2) (by decide)).add (low_dif (g:=total c) (rat_total c)
    (fun _ hn => (sm_total ha hn).differentiableAt (by simp)) shiftVector)

theorem first_pair_rat {c : Coeff} {r : Remaining} (ha : c.a ≠ 0) :
    Rat 2 (firstModel c r).rowR ∧ Rat 3 (firstModel c r).dr := by
  let M := firstModel c r
  let b : Coeff := ⟨c.a,c.b,c.l,r.K₀,r.p₂⟩
  have hp : Rat 0 (fun t => M.p t.1) := rat_P c
  have hq : Rat 0 (fun t => M.q t.1) := rat_Q c
  have hr : Rat 2 (fun t => M.lowR t.1) := by
    change Rat 2 (fun t => measuredR b t.1)
    simp only [measuredR,if_neg (show b.a ≠ 0 from ha)]
    exact rat_lowR ha
  have dp := low_dif (g:=M.p) hp (fun _ hn =>
    (sm_P (c:=c) ha hn).differentiableAt (by simp)) (formalVector 0)
  have dq := low_dif (g:=M.q) hq (fun _ hn =>
    (sm_Q (c:=c) ha hn).differentiableAt (by simp)) (formalVector 0)
  have dr := low_dif (g:=M.lowR) hr (fun _ hn =>
    (sm_measuredR (c:=b) hn).differentiableAt (by simp)) (formalVector 0)
  exact ⟨((hp.mul Rat.x).add (hq.mul Rat.y)).add hr,
    ((dp.mul Rat.x).add (dq.mul Rat.y)).add dr⟩

theorem contract {c : Coeff} {r : Remaining} (ha : c.a ≠ 0)
    (g : Rat 2 (cg c r 0)) (last : Rat 3 (cy c r 0)) :
    Rat 3 (fun t => rOne (firstModel c r) t 0) ∧ Rat 3 (lowerH c r) := by
  obtain ⟨row,dr⟩ := first_pair_rat (r:=r) ha
  have db := low_dif (g:=baseG c) (rat_baseG c) (fun _ hn =>
    (sm_baseG hn).differentiableAt (by simp)) (formalVector 0)
  have w : Rat 2 (Wfun c r) := (db.add (((Rat.k.mul Rat.d).mul row).div_const 3)).add g
  have rr : Rat 3 (fun t => rOne (firstModel c r) t 0) := by
    simp only [rOne,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add]
    exact dr
  exact ⟨rr,((w.formal (z:=0)).add (((Rat.k.mul Rat.d).mul rr).div_const 3)).add last⟩

end QSR.Integration.Ord.JetWeight
