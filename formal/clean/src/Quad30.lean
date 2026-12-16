import Terms30

/-! Quadratic position on the measured arc. We use the A29 analytic
representatives of the real quadratic formulas. Equality of representatives
identifies their images with the entries obtained from the full field solve.
For the contracted trace a separate real identity cancels both accelerations. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open private weight_real_t₀ weight_real_t₁ weight_real_t₂ weight_real_g from Bound29
open private weight_real_u₀ weight_real_u₁ weight_real_u₂ from Bound29
open private weight_real_v₀ weight_real_v₁ weight_real_M from Bound29
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1700000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem read_quad {v : m.interval → ℝ} {w : ℝ → ℝ} {z : K}
    {P : K → Prop} (rel : (realBridge h).rel v z)
    (rep : ∃ a : R, P (inc a) ∧ ∀ s, a.val s = (w s : ℂ))
    (same : ∀ s, v (Lead.center h s) = w s) : P z := by
  obtain ⟨a,eq,va⟩ := rel
  obtain ⟨b,hb,vb⟩ := rep
  have e : a = b := by
    apply Subtype.ext
    funext s
    change a.val s = b.val s
    rw [va,vb,Lead.sample,same]
  rw [← eq,e]
  exact hb

private theorem wb_base (c : Lead.Coeff) :
    Tracks (L h 1) (fun s => Lead.wb c (low m s)) := by
  obtain ⟨hk,hj,hd,_⟩ := affine_first h
  have nz (s : ℝ) : Lead.k (low m s) ≠ 0 := (Pivot.positive h s).ne'
  have nz2 (s : ℝ) : Lead.k (low m s)^2 ≠ 0 := pow_ne_zero 2 (nz s)
  have two := Tracks.const (L h 1) 2
  have l := Tracks.const (L h 1) c.l
  have a := Tracks.const (L h 1) c.a
  have b := Tracks.const (L h 1) c.b
  have p (i : Fin 3) := Tracks.const (L h 1) (c.p i)
  have fst := two.mul (((hd.div hk nz).sub (a.mul hj)).pow 2)
  have snd := ((weight_real_g h c).pow 2).div two (fun _ => two_ne_zero)
  have mid := (l.div two (fun _ => two_ne_zero)).mul
    (((hk.pow 2).mul (b.add (a.mul (hj.pow 2)))).add (a.div (hk.pow 2) nz2))
  have off := (hk.pow 2).mul
    ((((p 0).sub (hj.mul (p 1))).add ((hj.pow 2).mul (p 2))).sub (Tracks.const _ 1))
  exact ((((fst.add snd).add mid).sub ((l.pow 2).div two
    (fun _ => two_ne_zero))).sub off).sub ((p 2).div (hk.pow 2) nz2)

private theorem position_trace :
    k h * (q h r).v 0 () - 2/k h * (q h r).u 2 () -
      2*k h*j h*(q h r).v 1 () ∈ L h 1 := by
  let T := realBridge h
  have pos : T.PosRel (Lead.qpos m r) (q h r) := (domain_data h r).pos2
  have kr : T.rel (m.params r).k (k h) := (domain_data h r).k
  have jr : T.rel (m.params r).S (j h) := (domain_data h r).S
  have rel := T.sub (T.sub (T.mul kr (pos.v 0))
      (T.mul (T.div T.two kr (fun s => (m.k_pos r s).ne')) (pos.u 2)))
    (T.mul (T.mul (T.mul T.two kr) jr) (pos.v 1))
  refine read_quad h (P:=fun z => z ∈ L h 1) rel (wb_base h (Lead.par m r)) ?_
  intro s
  rw [← Lead.cancel _ _ (show Lead.k (low m s) ≠ 0 from (Pivot.positive h s).ne')]
  simp only [Lead.qeq,Lead.position_v r h,Lead.position_u r h]
  rfl

private theorem position_t_base (i : Fin 3) :
    Tracks (L h 1) (fun s => Lead.pos_t (Lead.par m r) (low m s) i) := by
  fin_cases i
  · exact weight_real_t₀ h _
  · exact weight_real_t₁ h _
  · exact weight_real_t₂ h _

private theorem position_u_one (i : Fin 3) :
    WeightTrack f (fun s => Lead.pos_u (Lead.par m r) (low m s) i) := by
  fin_cases i
  · exact weight_real_u₀ h _ f f.first_weight
  · exact weight_real_u₁ h _ f f.first_weight
  · exact weight_real_u₂ h _ f f.first_weight

private theorem position_v_one (i : Fin 2) :
    WeightTrack f (fun s => Lead.pos_v (Lead.par m r) (low m s) i) := by
  fin_cases i
  · exact weight_real_v₀ h _ f f.first_weight
  · exact weight_real_v₁ h _ f f.first_weight

private theorem position_pure_one :
    WeightTrack f (fun s => Lead.middle (Lead.par m r) (low m s)) := by
  have den := ((Tracks.const (L h 1) 2).mul (Tracks.const _ m.a)).mul (affine_first h).1
  exact (weight_real_M h (Lead.par m r) f f.first_weight).div den
    (fun s => mul_ne_zero (mul_ne_zero two_ne_zero m.a_ne) (Pivot.positive h s).ne')

theorem quadratic : Quad h r f := by
  have pos : (realBridge h).PosRel (Lead.qpos m r) (q h r) := (domain_data h r).pos2
  refine ⟨?_,?_,?_,?_,position_trace h r⟩
  · intro i
    refine read_quad h (P:=fun z => z ∈ L h 1) (pos.t i) (position_t_base h r i) ?_
    intro s
    rw [Lead.qeq]
    exact Lead.position_t r h (Lead.center h s) i
  · intro i
    refine read_quad h (P:=f.W 1) (pos.u i) (position_u_one h r f i) ?_
    intro s
    rw [Lead.qeq]
    exact Lead.position_u r h (Lead.center h s) i
  · intro i
    refine read_quad h (P:=f.W 1) (pos.v i) (position_v_one h r f i) ?_
    intro s
    rw [Lead.qeq]
    exact Lead.position_v r h (Lead.center h s) i
  · exact read_quad h (P:=f.W 1) pos.h (position_pure_one h r f)
      (fun s => Lead.qh r h (Lead.center h s))

end QSR.Integration.Ord.AxisField.Third
