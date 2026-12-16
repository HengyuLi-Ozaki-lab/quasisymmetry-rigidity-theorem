import MatchPull
import AxFrame
import RegSolve

/-! Match the undifferentiated and differentiated pieces of the cubic solve.
The tangent components can be evaluated with any fixed fourth derivative.
The normal and binormal tail use the actual fourth derivative. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff
set_option maxHeartbeats 600000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem match_frame (z : Pair) (s : ℝ) :
    (frame (m.params r)).BX (center h s) = (cf (par m r) r z).BX (jet m s) ∧
    (frame (m.params r)).BY (center h s) = (cf (par m r) r z).BY (jet m s) := by
  have hz (y) : (m.params r).D 0 y = 0 := by
    change m.D 0 y = 0
    simpa using m.D_restrict (fun _ => (0:ℝ)) y
  have hk : k (jet m s).1 ≠ 0 := (Pivot.positive h s).ne'
  obtain ⟨a,b,c,d⟩ := frame_eq r h (center h s)
  rw [(remove_convolutions (m.params r) hz (fun y => (m.k_pos r y).ne')).2,
    cf_BX _ _ _ _ hk,cf_BY _ _ _ _ hk]
  simp only [scalarFrame,a,b,c,d]
  exact ⟨rfl,rfl⟩

theorem match_lng (z : Pair) (s : ℝ) (i : Fin 4) :
    (third m r).lng i (center h s) = (raw (par m r) r z).lng i (jet m s) :=
  congrArg (fun a => a.lng i ()) (match_raw h r z s)

theorem match_vol (z : Pair) (s : ℝ) (i : Fin 3) :
    (third m r).vol i (center h s) = (raw (par m r) r z).vol i (jet m s) :=
  congrArg (fun a => a.vol i ()) (match_raw h r z s)

theorem match_rot (z : Pair) (s : ℝ) (i : Fin 3) :
    (third m r).rot i (center h s) = (raw (par m r) r z).rot i (jet m s) :=
  congrArg (fun a => a.rot i ()) (match_raw h r z s)

theorem match_t (z : Pair) (s : ℝ) (i : Fin 4) :
    (tri m r).t i (center h s) = (cp (par m r) r z).t i (jet m s) :=
  congrArg (fun a => -a.rad i () / (↑(3:ℕ):ℝ)) (match_raw h r z s)

theorem match_spin (z : Pair) (s : ℝ) (i : ℕ) :
    spin (frame (m.params r)) 3 (atY (tri m r).t) i (center h s) =
    spin (cf (par m r) r z) 3 (atY (cp (par m r) r z).t) i (jet m s) := by
  have atq (j : ℕ) : atY (tri m r).t j (center h s) =
      atY (cp (par m r) r z).t j (jet m s) := by
    unfold atY
    split
    · exact match_t h r z s _
    · rfl
  simp only [spin,atq]
  rfl

theorem match_Dt (s : ℝ) (i : Fin 4) :
    m.D ((tri m r).t i) (center h s) =
      formalD (top m s) ((cp (par m r) r (top m s)).t i) (jet m s) :=
  pullback_D h (fun t => match_t h r (top m s) t i) s
    (sm_cp_t (x:=jet m s) (c:=par m r) m.a_ne (Pivot.positive h s).ne' i)

theorem match_u (s : ℝ) (i : Fin 4) :
    (tri m r).u i (center h s) = (cp (par m r) r (top m s)).u i (jet m s) := by
  let t := center h s
  change ((third m r).lng i t + (2*m.D ((tri m r).t i) t +
    spin (frame (m.params r)) 3 (atY (tri m r).t) i.val t)) /
    (2*(m.params r).k t) = _
  rw [match_lng h r (top m s),match_Dt h r,match_spin h r (top m s)]
  rfl

theorem match_v (s : ℝ) (i : Fin 3) :
    (tri m r).v i (center h s) = (cp (par m r) r (top m s)).v i (jet m s) := by
  let t := center h s
  change -((third m r).vol i t + area (frame (m.params r)) (tri m r).u i t) *
    (m.params r).k t / ((i.val:ℝ)+1) = _
  rw [area,match_vol h r (top m s),match_u h r,match_u h r]
  rfl

theorem match_algebraic (z : Pair) (s : ℝ) :
    algebraic (frame (m.params r)) (third m r) (center h s) =
      algebraic (cf (par m r) r z) (raw (par m r) r z) (jet m s) := by
  have l (i : Fin 4) : left (frame (m.params r)) (third m r) (tri m r) i (center h s) =
      left (cf (par m r) r z) (raw (par m r) r z) (cp (par m r) r z) i (jet m s) := by
    rw [left,match_lng h r z,match_spin h r z]
    rfl
  simp only [algebraic,match_vol h r z s]
  unfold tri cp at l
  rw [l,l,l]
  rfl

theorem match_endRow (s : ℝ) :
    endRow (frame (m.params r)) (third m r) (tri m r) (center h s) =
      endRow (cf (par m r) r (top m s)) (raw (par m r) r (top m s))
        (cp (par m r) r (top m s)) (jet m s) := by
  have τ : (frame (m.params r)).τ (center h s) =
      (cf (par m r) r (top m s)).τ (jet m s) := torsion r h (center h s)
  obtain ⟨x,y⟩ := match_frame h r (top m s) s
  simp only [endRow,match_rot h r (top m s) s,τ,x,y,match_t h r (top m s) s,
    match_u h r s,match_v h r s]
  rfl

theorem match_g (s : ℝ) :
    sample h (gLower m r) s = cg (par m r) r 0 (jet m s) := by
  simp only [sample,gLower,match_algebraic h r 0 s,match_t h r 0 s]
  rfl

theorem match_y (s : ℝ) :
    sample h (yLower m r) s = cy (par m r) r (top m s) (jet m s) := by
  simp only [sample,yLower,match_endRow h r s,match_u h r s,match_v h r s]
  rfl

end QSR.Integration.Ord.Lead
