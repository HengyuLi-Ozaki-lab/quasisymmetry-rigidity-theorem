import LBaseRate43

/-! Read the scalar primitive on the same analytic mark as the
quadratic position. Division uses the nonvanishing real curvature. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
open private read_quad from Quad30
open private pow_rel from Normal34
open private real_binormal from Binormal34
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

private theorem norm_rel (mf : MeasuredFiber h f) :
    let T := realBridge h
    let c := Lead.par m r
    T.rel (fun t => Radial.x0 c (low m t.val)) f.x ∧
    T.rel (fun t => Radial.n0 c (low m t.val)) f.N ∧
    T.rel (fun t => Radial.dn c (low m t.val)) f.s := by
  intro T c
  have kr : T.rel (m.params r).k (k h) := (domain_data h r).k
  obtain ⟨p,q,ep,eq,hp,hq⟩ := mf.1
  have idn := Lead.identify h r
  have pr : T.rel (fun i => Lead.P c (low m i.val)) f.p :=
    ⟨p,ep.symm,fun s => (hp s).trans (congrArg Complex.ofReal (symbols h idn s).1.symm)⟩
  have qr : T.rel (fun i => Lead.Q c (low m i.val)) f.q :=
    ⟨q,eq.symm,fun s => (hq s).trans (congrArg Complex.ofReal (symbols h idn s).2.1.symm)⟩
  have coord (s : ℝ) := Radial.coordinates c (low m s) m.a_ne (Pivot.positive h s).ne'
  have xr : T.rel (fun t => Radial.x0 c (low m t.val)) f.x := by
    obtain ⟨u,eu,vu⟩ := T.div (T.mul (pow_rel h kr 3) pr) T.two (fun _ => two_ne_zero)
    exact ⟨u,eu,fun s => (vu s).trans (congrArg Complex.ofReal (coord s).1)⟩
  have yr : T.rel (fun t => Radial.y0 c (low m t.val)) f.y := by
    obtain ⟨u,eu,vu⟩ := qr
    exact ⟨u,eu,fun s => (vu s).trans (congrArg Complex.ofReal (coord s).2)⟩
  have nr : T.rel (fun t => Radial.n0 c (low m t.val)) f.N :=
    T.add (pow_rel h xr 2) (pow_rel h yr 2)
  refine ⟨xr,nr,?_⟩
  obtain ⟨u,eu,vu⟩ := real_rate h nr
  refine ⟨u,eu,fun s => ?_⟩
  rw [vu,Lead.sample,Lead.center_rate]
  exact congrArg Complex.ofReal (Radial.norm_rate h c s).deriv

private theorem primitive_rel :
    let w := q h r
    (realBridge h).rel (fun t => Lead.total (Lead.par m r) (low m t.val))
      (2*k h*w.h ()-w.u 1 ()/k h-k h*j h*w.v 0 ()) := by
  intro w
  let T := realBridge h
  have pos : T.PosRel (Lead.qpos m r) (q h r) := (domain_data h r).pos2
  have kr : T.rel (m.params r).k (k h) := (domain_data h r).k
  have jr : T.rel (m.params r).S (j h) := (domain_data h r).S
  have rel := T.sub (T.sub (T.mul (T.mul T.two kr) pos.h)
      (T.div (pos.u 1) kr (fun s => (m.k_pos r s).ne')))
    (T.mul (T.mul kr jr) (pos.v 0))
  obtain ⟨u,eu,vu⟩ := rel
  refine ⟨u,eu,fun s => ?_⟩
  rw [vu,Lead.sample,Lead.qh r h]
  simp only [Lead.qeq,Lead.position_v r h,Lead.position_u r h]
  exact congrArg Complex.ofReal (real_binormal (Lead.par m r) (low m s)
    m.a_ne (Pivot.positive h s).ne')

theorem total_base (mf : MeasuredFiber h f) :
    let w := q h r
    let a := (fr h r).a
    (2*k h*w.h ()-w.u 1 ()/k h-k h*j h*w.v 0 ()) -
      (a/(4*k h^4)*f.s + f.x*(1/2-f.N*a^2/(4*k h^6))-f.N*j h*a^2/k h^4) ∈ L h 0 := by
  intro w a
  let T := realBridge h
  let c := Lead.par m r
  have kr : T.rel (m.params r).k (k h) := (domain_data h r).k
  have jr : T.rel (m.params r).S (j h) := (domain_data h r).S
  have ar : T.rel (fun _ => c.a) a := T.base c.a
  have four : T.rel (fun _ => 4) 4 := by simpa using T.nat 4
  have nz (n : ℕ) (t : m.interval) : (m.params r).k t ^ n ≠ 0 :=
    pow_ne_zero _ (m.k_pos r t).ne'
  have nz4 (n : ℕ) (t : m.interval) : 4*(m.params r).k t ^ n ≠ 0 :=
    mul_ne_zero (by norm_num) (nz n t)
  obtain ⟨x,N,s⟩ := norm_rel h r f mf
  have first := T.mul (T.div ar (T.mul four (pow_rel h kr 4)) (nz4 4)) s
  have second := T.mul x (T.sub (T.div T.one T.two (fun _ => two_ne_zero))
    (T.div (T.mul N (pow_rel h ar 2)) (T.mul four (pow_rel h kr 6)) (nz4 6)))
  have third := T.div (T.mul (T.mul N jr) (pow_rel h ar 2)) (pow_rel h kr 4) (nz 4)
  have rel := T.sub (primitive_rel h r) (T.sub (T.add first second) third)
  exact read_quad h (P:=fun z => z ∈ L h 0) rel (Radial.rest_tracks h c)
    (fun t => Radial.identity c (low m t) m.a_ne (Pivot.positive h t).ne')

end QSR.Integration.Ord.AxisField.Third
