import Assembly35

/-! The measured trace has a zeroth-layer remainder after the radial
quadratic is removed. Differentiating therefore costs just one layer. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
open private read_quad from Quad30
open private pow_rel from Normal34
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2200000

private def traceRest (c : Lead.Coeff) (y : Low) :=
  c.l/2*(Lead.k y^2*(c.b+c.a*Lead.j y^2)+c.a/Lead.k y^2)-c.l^2/2-
  Lead.k y^2*(c.p 0-Lead.j y*c.p 1+Lead.j y^2*c.p 2-1)-c.p 2/Lead.k y^2

private theorem trace_real (c : Lead.Coeff) (y : Low) (ha : c.a ≠ 0) (hk : Lead.k y ≠ 0) :
    Lead.wc c y - c.a^2/(8*Lead.k y^4)*((Lead.k y^3*Lead.P c y/2)^2+(Lead.Q c y)^2)
      = traceRest c y := by
  rw [Lead.cancel c y hk]
  unfold Lead.wb Lead.P Lead.Q traceRest
  field_simp [ha,hk]
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem track_rest (c : Lead.Coeff) :
    Tracks (L h 0) (fun s => traceRest c (low m s)) := by
  have hk : Tracks (L h 0) (fun s => Lead.k (low m s)) := (tracks_pair h (le_refl 0)).1
  have hj : Tracks (L h 0) (fun s => Lead.j (low m s)) := (tracks_pair h (le_refl 0)).2
  have nz (s : ℝ) : Lead.k (low m s)^2 ≠ 0 := pow_ne_zero _ (Pivot.positive h s).ne'
  have two := Tracks.const (L h 0) 2
  have l := Tracks.const (L h 0) c.l
  have a := Tracks.const (L h 0) c.a
  have b := Tracks.const (L h 0) c.b
  have p (i : Fin 3) := Tracks.const (L h 0) (c.p i)
  have first := (l.div two (fun _ => two_ne_zero)).mul
    (((hk.pow 2).mul (b.add (a.mul (hj.pow 2)))).add (a.div (hk.pow 2) nz))
  have off := (hk.pow 2).mul
    ((((p 0).sub (hj.mul (p 1))).add ((hj.pow 2).mul (p 2))).sub (Tracks.const _ 1))
  exact ((first.sub ((l.pow 2).div two (fun _ => two_ne_zero))).sub off).sub
    ((p 2).div (hk.pow 2) nz)

theorem trace_base (mf : MeasuredFiber h f) :
    let w := q h r
    k h*w.v 0 ()-2/k h*w.u 2 ()-2*k h*j h*w.v 1 () - areaScale h r*f.N ∈ L h 0 := by
  intro w
  let T := realBridge h
  let c := Lead.par m r
  have pos : T.PosRel (Lead.qpos m r) (q h r) := (domain_data h r).pos2
  have kr : T.rel (m.params r).k (k h) := (domain_data h r).k
  have jr : T.rel (m.params r).S (j h) := (domain_data h r).S
  have rel := T.sub (T.sub (T.mul kr (pos.v 0))
      (T.mul (T.div T.two kr (fun s => (m.k_pos r s).ne')) (pos.u 2)))
    (T.mul (T.mul (T.mul T.two kr) jr) (pos.v 1))
  obtain ⟨a,b,ea,eb,ha,hb⟩ := mf.1
  have idn := Lead.identify h r
  have pr : T.rel (fun i => Lead.P c (low m i.val)) f.p :=
    ⟨a,ea.symm,fun s => (ha s).trans (congrArg Complex.ofReal (symbols h idn s).1.symm)⟩
  have qr : T.rel (fun i => Lead.Q c (low m i.val)) f.q :=
    ⟨b,eb.symm,fun s => (hb s).trans (congrArg Complex.ofReal (symbols h idn s).2.1.symm)⟩
  have xr := T.div (T.mul (pow_rel h kr 3) pr) T.two (fun _ => two_ne_zero)
  have nr := T.add (pow_rel h xr 2) (pow_rel h qr 2)
  have ar : T.rel (fun _ => c.a) (fr h r).a := T.base c.a
  have eight : T.rel (fun _ => 8) 8 := by simpa using T.nat 8
  have scale := T.div (pow_rel h ar 2) (T.mul eight (pow_rel h kr 4))
    (fun i => mul_ne_zero (by norm_num) (pow_ne_zero _ (m.k_pos r i).ne'))
  refine read_quad h (P:=fun z => z ∈ L h 0) (T.sub rel (T.mul scale nr)) (track_rest h c) ?_
  intro s
  rw [← trace_real c (low m s) m.a_ne (Pivot.positive h s).ne']
  simp only [Lead.qeq,Lead.position_v r h,Lead.position_u r h]
  rfl

theorem trace_delta (mf : MeasuredFiber h f) :
    let w := q h r
    δ (k h*w.v 0 ()-2/k h*w.u 2 ()-2*k h*j h*w.v 1 ()) - areaScale h r*f.s ∈ L h 1 := by
  have t := deriv_layer δ (k h) (j h) (trace_base h r f mf)
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,←sub_sub] at t
  have z := add_mem t (mul_mem f.Nz_mem.1 (deriv_layer δ (k h) (j h) (scales h r).1))
  rw [sub_add_cancel] at z
  exact z

end QSR.Integration.Ord.AxisField.Third
