import Physical15

/-! Directional calculus at t=0, with the field variable s left free. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Lead
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000

def lineAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : ℝ → E)
    (s t : ℝ) : E := v s + t • w s

@[simp] theorem line_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : ℝ → E)
    (s : ℝ) : lineAt v w s 0 = v s := by simp [lineAt]

structure Dual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : IntermediateField ℂ K) (v w : ℝ → E) (f : E → ℝ) : Prop where
  base : Tracks L (fun s => f (v s))
  rate : ∃ b : ℝ → ℝ, Tracks L b ∧ ∀ s, HasDerivAt (fun t => f (lineAt v w s t)) (b s) 0

namespace Dual
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : IntermediateField ℂ K} {v w : ℝ → E} {f g : E → ℝ}

theorem const (c : ℝ) : Dual U v w (fun _ => c) :=
  ⟨Tracks.const U c,_,Tracks.const U 0,fun _ => hasDerivAt_const 0 c⟩

theorem coordinate (hv : Tracks U (fun s => f (v s))) (hw : Tracks U (fun s => f (w s)))
    (a : ∀ s t, f (lineAt v w s t) = f (v s) + t * f (w s)) : Dual U v w f := by
  refine ⟨hv,_,hw,fun s => ?_⟩
  simp only [a]
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (f (w s))).const_add (f (v s))

theorem add (p : Dual U v w f) (q : Dual U v w g) : Dual U v w (fun x => f x + g x) := by
  obtain ⟨a,ha,da⟩ := p.rate
  obtain ⟨b,hb,db⟩ := q.rate
  exact ⟨p.base.add q.base,_,ha.add hb,fun s => (da s).add (db s)⟩

theorem sub (p : Dual U v w f) (q : Dual U v w g) : Dual U v w (fun x => f x - g x) := by
  obtain ⟨a,ha,da⟩ := p.rate
  obtain ⟨b,hb,db⟩ := q.rate
  exact ⟨p.base.sub q.base,_,ha.sub hb,fun s => (da s).sub (db s)⟩

theorem neg (p : Dual U v w f) : Dual U v w (fun x => - f x) := by
  obtain ⟨a,ha,da⟩ := p.rate
  exact ⟨p.base.neg,_,ha.neg,fun s => (da s).neg⟩

theorem mul (p : Dual U v w f) (q : Dual U v w g) : Dual U v w (fun x => f x * g x) := by
  obtain ⟨a,ha,da⟩ := p.rate
  obtain ⟨b,hb,db⟩ := q.rate
  exact ⟨p.base.mul q.base,_,(ha.mul q.base).add (p.base.mul hb),fun s => by
    simpa only [line_zero] using (da s).mul (db s)⟩

theorem div (p : Dual U v w f) (q : Dual U v w g) (n : ∀ s, g (v s) ≠ 0) :
    Dual U v w (fun x => f x / g x) := by
  obtain ⟨a,ha,da⟩ := p.rate
  obtain ⟨b,hb,db⟩ := q.rate
  refine ⟨p.base.div q.base n,_,((ha.mul q.base).sub (p.base.mul hb)).div
    (q.base.pow 2) (fun s => pow_ne_zero 2 (n s)),fun s => ?_⟩
  simpa only [line_zero] using (da s).div (db s) (by simp only [line_zero]; exact n s)

theorem pow (p : Dual U v w f) (n : ℕ) : Dual U v w (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul p

theorem derivative (p : Dual U v w f) (diff : ∀ s, DifferentiableAt ℝ f (v s)) :
    Tracks U (fun s => fderiv ℝ f (v s) (w s)) := by
  obtain ⟨a,ha,da⟩ := p.rate
  have e : (fun s => fderiv ℝ f (v s) (w s)) = a := by
    funext s
    have path : HasDerivAt (lineAt v w s) (w s) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (w s)).const_add (v s)
    have df := (diff s).hasFDerivAt
    rw [← line_zero v w s] at df
    simpa only [line_zero] using (df.comp_hasDerivAt 0 path).unique (da s)
  exact e.symm ▸ ha

end Dual
end QSR.Integration.Ord.AxisField
