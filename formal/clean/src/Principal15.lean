import Scalar15
import Ordinary14

/-! The four leading coefficients lie in the first layer on genuine
arclength. Ordinary values are used only to prove nonvanishing in K. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1100000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ} {A : Data}

def L (h : Ready u m) (n : ℕ) := layer δ (inc (curvature h)) (inc (shear h)) n

theorem tracks_pair (h : Ready u m) {n j : ℕ} (hj : j ≤ n) :
    Tracks (L h n) (deriv^[j] (Pivot.k m)) ∧ Tracks (L h n) (deriv^[j] (S m)) := by
  have pair := pair_mem δ (inc (curvature h)) (inc (shear h)) hj
  exact ⟨Tracks.jet (fun t => (h.analytic t).2.1) pair.1,
    Tracks.jet (fun t => (h.analytic t).2.2.2.2) pair.2⟩

theorem leading (h : Ready u m) (hn : A.a ≠ 0) :
    Tracks (L h 1) (fun s => A.p (low m s)) ∧ Tracks (L h 1) (fun s => A.q (low m s)) ∧
    Tracks (L h 1) (fun s => A.c (low m s)) ∧ Tracks (L h 1) (fun s => A.e (low m s)) := by
  have k : Tracks (L h 1) (Pivot.k m) := (tracks_pair h (show 0 ≤ 1 by decide)).1
  have j : Tracks (L h 1) (S m) := (tracks_pair h (show 0 ≤ 1 by decide)).2
  have dk : Tracks (L h 1) (deriv (Pivot.k m)) := (tracks_pair h (show 1 ≤ 1 by decide)).1
  have dj : Tracks (L h 1) (deriv (S m)) := (tracks_pair h (show 1 ≤ 1 by decide)).2
  have nz (s : ℝ) : Pivot.k m s ≠ 0 := (Pivot.positive h s).ne'
  have a := Tracks.const (L h 1) A.a
  have b := Tracks.const (L h 1) A.b
  have p : Tracks (L h 1) (fun s => A.p (low m s)) := by
    simp only [Data.p,low,first_pair h,J]
    exact ((Tracks.const _ 8).mul ((dk.div k nz).sub (a.mul j))).div (a.mul k)
      (fun s => mul_ne_zero hn (nz s))
  have q : Tracks (L h 1) (fun s => A.q (low m s)) := by
    simp only [Data.q,low,first_pair h,J]
    have v := (a.div (k.pow 2) (fun s => pow_ne_zero 2 (nz s))).sub
      ((k.pow 2).mul ((b.add (a.mul (j.pow 2))).add dj))
    exact (((Tracks.const _ (-4)).mul (k.pow 2)).mul
      (v.div (Tracks.const _ 2) (fun _ => two_ne_zero))).div a (fun _ => hn)
  have i := ((a.neg.mul j).mul (k.pow 2)).div (Tracks.const _ 6) (fun _ => by norm_num)
  exact ⟨p,q,(i.mul p).sub ((a.mul q).div (k.pow 3) (fun s => pow_ne_zero 3 (nz s))),
    (i.mul q).add (((a.mul (k.pow 3)).mul p).div (Tracks.const _ 4) (fun _ => by norm_num))⟩

theorem det_field {r : Remaining} (h : Ready u m) (idn : Identification m r A)
    (ord : ∃ s, Pivot.Ordinary m s) {p q c e : R}
    (hp : ∀ s, p.val s = ↑(A.p (low m s))) (hq : ∀ s, q.val s = ↑(A.q (low m s)))
    (hc : ∀ s, c.val s = ↑(A.c (low m s))) (he : ∀ s, e.val s = ↑(A.e (low m s))) :
    inc p * inc e - inc q * inc c ≠ 0 := by
  obtain ⟨s,hs⟩ := ord
  have det : A.det (low m s) ≠ 0 := by
    rw [(symbols h idn s).2.2.2.2]
    exact (Pivot.ordinary_iff h s).mp hs
  intro z
  rw [← map_mul,← map_mul,← map_sub,← map_zero inc] at z
  have v : p.val s * e.val s - q.val s * c.val s = 0 :=
    congrArg (value s) (inc_injective z)
  rw [hp,hq,hc,he,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_sub] at v
  exact det (Complex.ofReal_eq_zero.mp v)

theorem pair_iter (h : Ready u m) (n : ℕ) :
    (deriv^[n] (J m)) = fun s => (deriv^[n] (Pivot.k m) s, deriv^[n] (S m) s) := by
  have sm (f : ℝ → ℝ) (hf : ∀ s, AnalyticAt ℝ f s) (j : ℕ) (s : ℝ) :
      AnalyticAt ℝ (deriv^[j] f) s := by
    induction j with
    | zero => exact hf s
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.deriv
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',Function.iterate_succ_apply']
    funext s
    exact (((sm _ (fun t => (h.analytic t).2.1) n s).differentiableAt.hasDerivAt).prodMk
      (sm _ (fun t => (h.analytic t).2.2.2.2) n s).differentiableAt.hasDerivAt).deriv

end QSR.Integration.Ord.AxisField
