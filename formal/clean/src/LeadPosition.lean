import LeadRate

/-! Evaluate all eight solved entries of the partial quadratic
position at the actual real derivatives of the marked data. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def par (m : Mark Ω B Ψ) (r : Remaining) : Coeff := ⟨m.a,m.b,m.lam,r.K₀,r.p₂⟩
def pos2 (m : Mark Ω B Ψ) (r : Remaining) :=
  partialSolve (scalarFrame (m.params r)) (scalarLower (m.params r))

def pos_t (c : Coeff) (y : Low) (a : Fin 3) :=
  if a = 0 then t₀ c y else if a = 1 then t₁ c y else t₂ c y

def pos_u (c : Coeff) (y : Low) (a : Fin 3) :=
  if a = 0 then u₀ c y else if a = 1 then u₁ c y else u₂ c y

def pos_v (c : Coeff) (y : Low) (a : Fin 2) :=
  if a = 0 then v₀ c y else v₁ c y

theorem arcD {F : m.interval → ℝ} {g : ℝ → ℝ} {v : ℝ}
    (eq : ∀ s, F s = g s.val) (s : m.interval) (dv : HasDerivAt g v s.val) :
    m.D F s = v := by
  rw [show F = fun s => g s.val from funext eq,m.D_restrict g s,dv.deriv]

variable (r : Remaining) (h : Ready u m) (s : m.interval)
include h

theorem torsion :
    (m.params r).τ s = tau (par m r) (low m s.val) := by
  have rel := shear_formula h s.val
  rw [show (m.params r).τ s = Pivot.T m s.val from rfl]
  unfold tau g e low
  rw [first_pair h]
  simp only [Pivot.g₂] at rel
  simp only [J,j,k,low,par,first_pair h]
  linarith only [rel]

theorem frame_eq :
    let y := low m s.val
    let c := par m r
    U (m.params r) s = U₀ c y ∧ Vx (m.params r) s = V₀ c y ∧
      W (m.params r) s = W₀ c y ∧ Z (m.params r) s = d y := by
  obtain ⟨K,J,_,_⟩ := components h s.val
  have hk : k (low m s.val) ≠ 0 := (Pivot.positive h s.val).ne'
  have inv : (m.params r).D (fun t => 1 / (m.params r).k t) s =
      -d (low m s.val)/(k (low m s.val))^2 := by
    have u := (hasDerivAt_const s.val (1:ℝ)).div K hk
    exact arcD (fun _ => rfl) s (u.congr_deriv (by ring))
  have prod : (m.params r).D (fun t => (m.params r).k t * (m.params r).S t) s =
      d (low m s.val)*j (low m s.val)+k (low m s.val)*e (low m s.val) :=
    arcD (fun _ => rfl) s (K.mul J)
  refine ⟨?_,?_,?_,arcD (fun _ => rfl) s K⟩
  · rw [U,inv,torsion r h]
    rfl
  · rw [Vx,prod,torsion r h]
    rfl
  · rw [W,torsion r h]
    rfl

theorem position_t (a : Fin 3) :
    (pos2 m r).t a s = pos_t (par m r) (low m s.val) a := by
  obtain ⟨ex,ey,ew,ez⟩ := frame_eq r h s
  change -radBase (m.params r) s a / (↑(2:ℕ):ℝ) = _
  unfold radBase
  rw [ex,ey,ew,ez]
  let y := low m s.val
  let c := par m r
  have hk : k y ≠ 0 := (Pivot.positive h s.val).ne'
  simp only [show (m.params r).k s = k y from rfl,show (m.params r).S s = j y from rfl,
    show (m.params r).a = c.a from rfl,show (m.params r).b = c.b from rfl]
  fin_cases a <;> norm_num [pos_t,t₀,t₁,t₂,U₀,V₀,W₀] <;>
    change _ = _ <;> field_simp <;> ring!

theorem rate_t (a : Fin 3) :
    (m.params r).D ((pos2 m r).t a) s =
      (if a = 0 then dt₀ (par m r) (low m s.val)
        else if a = 1 then dt₁ (par m r) (low m s.val)
        else dt₂ (par m r) (low m s.val)) := by
  fin_cases a
  · exact arcD (fun t => position_t r h t 0) s (dt0 (par m r) h s.val)
  · exact arcD (fun t => position_t r h t 1) s (dt1 (par m r) h s.val)
  · exact arcD (fun t => position_t r h t 2) s (dt2 (par m r) h s.val)

theorem position_u (a : Fin 3) :
    (pos2 m r).u a s = pos_u (par m r) (low m s.val) a := by
  obtain ⟨ex,ey,ew,ez⟩ := frame_eq r h s
  change (lngBase (m.params r) s a +
    (2*(m.params r).D ((pos2 m r).t a) s +
      spin (scalarFrame (m.params r)) 2 (atY (pos2 m r).t) a.val s)) /
      (2*(m.params r).k s) = _
  unfold lngBase
  rw [ex,ey,ew,ez,rate_t r h s]
  let y := low m s.val
  let c := par m r
  have hk : k y ≠ 0 := (Pivot.positive h s.val).ne'
  fin_cases a <;>
    norm_num [pos_u,u₀,u₁,u₂,atY,spin,position_t r h s,pos_t,scalarFrame,V₁,W₁,Z₁,
      show (m.params r).k s = k y from rfl,show (m.params r).S s = j y from rfl,
      show (m.params r).a = c.a from rfl,show (m.params r).b = c.b from rfl,
      show (m.params r).p₂ = c.p from rfl] <;> ring!

theorem position_v (a : Fin 2) :
    (pos2 m r).v a s = pos_v (par m r) (low m s.val) a := by
  change -(0 + area (scalarFrame (m.params r)) (pos2 m r).u a s) * (m.params r).k s /
    ((a.val:ℝ)+1) = _
  let y := low m s.val
  fin_cases a <;> norm_num [area,scalarFrame,position_u r h s,pos_u,pos_v,v₀,v₁, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (m.params r).k s = k y from rfl,show (m.params r).S s = j y from rfl] <;> ring!

end QSR.Integration.Ord.Lead
