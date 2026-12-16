import MatchRaw
import RegSeries

/-! Position, Frenet velocity and all four corrected lower tensors evaluated
on the real jet. Parameters used in formal functions stay fixed during the
chain rule, including any prescribed value of the fourth derivative. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem pullback_D {F : m.interval → ℝ} {A : Jet → ℝ}
    (eq : ∀ t : ℝ, F (center h t) = A (jet m t)) (s : ℝ)
    (sm : ContDiffAt ℝ ∞ A (jet m s)) :
    m.D F (center h s) = formalD (top m s) A (jet m s) := by
  have e : sample h F = A ∘ jet m := funext eq
  rw [center_rate,e]
  exact ((sm.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (jet_deriv h s)).deriv

def markedP (m : Mark Ω B Ψ) (r : Remaining) :=
  pos (m.params r) (qpos m r) (emptyPos 3)

def symbolicP (c : Coeff) (r : Remaining) (z : Pair) :=
  pos (config c r z) (quadratic c) (emptyPos 3)

theorem match_pos (z : Pair) (s : ℝ) :
    markedP m r (center h s) = symbolicP (par m r) r z (jet m s) := by
  let t := center h s
  have at₁ (i : Fin 3) : (qpos m r).t i t = pos_t (par m r) (low m s) i := by
    rw [qeq]
    exact position_t r h t i
  have at₂ (i : Fin 3) : (qpos m r).u i t = pos_u (par m r) (low m s) i := by
    rw [qeq]
    exact position_u r h t i
  have at₃ (i : Fin 2) : (qpos m r).v i t = pos_v (par m r) (low m s) i := by
    rw [qeq]
    exact position_v r h t i
  funext n i
  match n,i with
  | 0, _ | 1,0 | 1,1 | 1,_+2 | _+4,_ => rfl
  | 2,i =>
    change posVec (qpos m r) t i = posVec (quadratic (par m r)) (jet m s) i
    cases i <;> simp only [posVec,atY,vCoeff,quadratic,qh r h t] <;>
      split_ifs <;> (first | rfl | (simp only [at₁,at₂,at₃]; rfl))
  | 3,i =>
    cases i <;> simp only [markedP,symbolicP,pos,posVec,atY,vCoeff,emptyPos] <;>
      split_ifs <;> rfl

theorem match_arc (s : ℝ) :
    arc (m.params r) (markedP m r) (center h s) =
      arc (config (par m r) r (top m s)) (symbolicP (par m r) r (top m s)) (jet m s) := by
  let P := markedP m r
  let Q := symbolicP (par m r) r (top m s)
  have eq (t : ℝ) : P (center h t) = Q (jet m t) := match_pos h r _ t
  funext n i
  have sm : ContDiffAt ℝ ∞ (fun x => Q x n i) (jet m s) :=
    sm_pos (c:=par m r) (r:=r) (z:=top m s) (x:=jet m s) m.a_ne (Pivot.positive h s).ne' n i
  have a := pullback_D h (F:=fun y => (P y n i).1) (A:=fun x => (Q x n i).1)
    (fun t => by simp only [eq t]) s sm.fst
  have b := pullback_D h (F:=fun y => (P y n i).2.1) (A:=fun x => (Q x n i).2.1)
    (fun t => by simp only [eq t]) s sm.snd.fst
  have c := pullback_D h (F:=fun y => (P y n i).2.2) (A:=fun x => (Q x n i).2.2)
    (fun t => by simp only [eq t]) s sm.snd.snd
  change arc (m.params r) P (center h s) n i = arc _ Q (jet m s) n i
  have md : (m.params r).D = m.D := rfl
  simp only [arc,config,md,a,b,c,eq s,torsion r h (center h s)]
  rfl

def atPoint {ι : Type*} {n : ℕ} (g : Lower ℝ ι n) (t : ι) : Lower ℝ Unit n :=
  ⟨fun i _ => g.rad i t, fun i _ => g.lng i t, fun i _ => g.vol i t, fun i _ => g.rot i t⟩

theorem match_raw (z : Pair) (s : ℝ) :
    atPoint (third m r) (center h s) = atPoint (raw (par m r) r z) (jet m s) := by
  rw [raw_zero,← raw_zero (par m r) r (top m s)]
  change atPoint (completeLower (m.params r) 3 (markedP m r)) _ =
    atPoint (completeLower (config (par m r) r (top m s)) 3
      (symbolicP (par m r) r (top m s))) _
  simp only [atPoint,completeLower,lower,divided,numerator,match_arc h r s,
    match_pos h r (top m s) s]
  rfl

end QSR.Integration.Ord.Lead
