import LeadPosition
import LeadFlow

/-! Identify the principal row on the actual marked curve.
The argument does not require the mark to be ordinary. -/

noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (r : Remaining) (h : Ready u m) (s : m.interval)
include h

theorem rates :
    let c := par m r
    let p := pos2 m r
    m.D (p.u 1) s = vel m (u₁ c) s.val ∧ m.D (p.u 2) s = vel m (u₂ c) s.val ∧
    m.D (p.v 0) s = vel m (v₀ c) s.val ∧ m.D (p.v 1) s = vel m (v₁ c) s.val := by
  have hk : k (low m s.val) ≠ 0 := (Pivot.positive h s.val).ne'
  exact ⟨arcD (fun t => position_u r h t 1) s (rate h s.val (sm_u₁ hk)),
    arcD (fun t => position_u r h t 2) s (rate h s.val (sm_u₂ hk)),
    arcD (fun t => position_v r h t 0) s (rate h s.val (sm_v₀ hk)),
    arcD (fun t => position_v r h t 1) s (rate h s.val (sm_v₁ hk))⟩

theorem value_mixed :
    ry (m.params r) s + mixed (scalarFrame (m.params r)) (pos2 m r) s =
    M (par m r) (low m s.val) := by
  let y := low m s.val
  let c := par m r
  obtain ⟨U,V,W,Z⟩ := frame_eq r h s
  obtain ⟨_,du,dv,dv'⟩ := rates r h s
  have comb := comboW h s.val c
  dsimp only [c] at comb
  simp only [show (m.params r).D = m.D from rfl,
    show m.D (m.params r).k s = d (low m s.val) from Z,mixed,scalarFrame,ry,dot,M,← comb,position_t r h s,position_u r h s,
    position_v r h s,du,dv,dv',U,V,W,Z,torsion r h s,
    show (m.params r).k s = k y from rfl,show (m.params r).S s = j y from rfl,
    show (m.params r).a = c.a from rfl,show (m.params r).b = c.b from rfl]
  norm_num [pos_u,pos_v,pos_t,V₁,W₁,Z₁,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  ring!

theorem value_x :
    xPart (scalarFrame (m.params r)) (pos2 m r) s =
    x₀ (par m r) (low m s.val) + vel m (pre (par m r)) s.val := by
  let y := low m s.val
  let c := par m r
  obtain ⟨U,V,W,Z⟩ := frame_eq r h s
  obtain ⟨du,_,dv,_⟩ := rates r h s
  rw [comboX h]
  simp only [show (m.params r).D = m.D from rfl,xPart,scalarFrame,dot,x₀,position_t r h s,position_u r h s,
    position_v r h s,du,dv,U,V,W,Z,torsion r h s,
    show (m.params r).k s = k y from rfl,show (m.params r).S s = j y from rfl,
    show (m.params r).a = c.a from rfl,show (m.params r).b = c.b from rfl]
  norm_num [pos_u,pos_v,pos_t,V₁,W₁,Z₁,
    show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  ring!

theorem value_r :
    rx (m.params r) s = xr (par m r) (low m s.val) := by
  obtain ⟨K,J,_,_⟩ := components h s.val
  have prod : (m.params r).D (fun t => (m.params r).k t * (m.params r).S t) s =
      d (low m s.val)*j (low m s.val)+k (low m s.val)*e (low m s.val) :=
    arcD (fun _ => rfl) s (K.mul J)
  rw [rx,prod,torsion r h s,(show (m.params r).D (m.params r).k s =
    d (low m s.val) from (frame_eq r h s).2.2.2)]
  rfl

theorem scalar_derivative :
    scalarExpression (m.params r) s =
    remainder (par m r) (low m s.val) + vel m (total (par m r)) s.val := by
  let c := par m r
  let y := low m s.val
  let F := fun z => (ry (m.params r) z +
    mixed (scalarFrame (m.params r)) (pos2 m r) z) / (2*c.a*(m.params r).k z)
  have me : F = fun t : m.interval => middle c (low m t.val) := by
    funext z
    unfold F
    rw [value_mixed r h z]
    rfl
  change rx (m.params r) s + xPart (scalarFrame (m.params r)) (pos2 m r) s +
    2*k y*m.D F s + 2*(2*c.a*k y*j y-(m.params r).D (m.params r).k s)*F s = _
  rw [me,value_r r h s,value_x r h s,m.D_restrict (fun t => middle c (low m t)),
    (show (m.params r).D (m.params r).k s = d (low m s.val) from (frame_eq r h s).2.2.2)]
  have rel := comboH (c:=c) h s.val m.a_ne
  unfold remainder
  dsimp only [c,y] at rel ⊢
  linarith only [rel]

theorem scalar_affine :
    let y := low m s.val
    let z := (jet m s.val).2
    let c := par m r
    scalarExpression (m.params r) s =
      P c y*z.1 + Q c y*z.2 + lowR c y := by
  rw [scalar_derivative r h s]
  exact affine (par m r) (jet m s.val) m.a_ne (Pivot.positive h s.val).ne'

end QSR.Integration.Ord.Lead
