import Assembly2
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Ordinary charts of the first two corrected equations

Each pair is (curvature, shear), indexed by the order of its
arclength derivative. The two lower-order remainders are explicit
arguments. Their identification with the recursive tensor rows is
a separate hypothesis. -/

noncomputable section
namespace QSR.Integration.Ord
open Filter Set QSR.Target QSR.LocalJet QSR.AxisData QSR.Projection QSR.Projection.Gauged
open scoped Topology ContDiff

abbrev Pair := ℝ × ℝ
abbrev Low := Pair × Pair × Pair
abbrev Jet := Low × Pair
abbrev State := Low × ℝ

def lowRate (x : Jet) : Low := (x.1.2.1,x.1.2.2,x.2)

structure Data where
  a : ℝ
  b : ℝ
  lowR : Low → ℝ
  lowH : Jet → ℝ
  sr : ∀ y, 0 < y.1.1 → ContDiffAt ℝ 2 lowR y
  sh : ∀ x, 0 < x.1.1.1 → ContDiffAt ℝ 1 lowH x

namespace Data
variable (A : Data)

def p (y : Low) : ℝ := 8 * (y.2.1.1 / y.1.1 - A.a*y.1.2) / (A.a*y.1.1)
def q (y : Low) : ℝ := -4 * y.1.1^2 *
    ((A.a/y.1.1^2 - y.1.1^2 * (A.b+A.a*y.1.2^2+y.2.1.2))/2) / A.a
def c (y : Low) : ℝ :=
  -A.a*y.1.2*y.1.1^2/6*A.p y - A.a*A.q y/y.1.1^3
def e (y : Low) : ℝ :=
  -A.a*y.1.2*y.1.1^2/6*A.q y + A.a*y.1.1^3*A.p y/4
def det (y : Low) := A.p y * A.e y - A.q y * A.c y

def rowR (x : Jet) := A.p x.1*x.2.1 + A.q x.1*x.2.2 + A.lowR x.1
def rowH (x : Jet) (z : Pair) := A.c x.1*z.1 + A.e x.1*z.2 + A.lowH x
def dr (x : Jet) :=
  fderiv ℝ A.p x.1 (lowRate x) * x.2.1 +
  fderiv ℝ A.q x.1 (lowRate x) * x.2.2 + fderiv ℝ A.lowR x.1 (lowRate x)
def fourth (x : Jet) : Pair :=
  ((A.q x.1*A.lowH x - A.e x.1*A.dr x)/A.det x.1,
   (A.c x.1*A.dr x - A.p x.1*A.lowH x)/A.det x.1)

def field (x : Jet) : Jet := (lowRate x,A.fourth x)

theorem smooth_p {y : Low} (ha : A.a ≠ 0) (hk : 0 < y.1.1) :
    ContDiffAt ℝ 2 A.p y := by
  unfold p
  fun_prop (disch := simp [ha, hk.ne'])

theorem smooth_q {y : Low} (ha : A.a ≠ 0) (hk : 0 < y.1.1) :
    ContDiffAt ℝ 2 A.q y := by
  unfold q
  fun_prop (disch := simp [ha, hk.ne'])

theorem smooth_system {y : Low} (ha : A.a ≠ 0) (hk : 0 < y.1.1) :
    ContDiffAt ℝ 1 A.p y ∧ ContDiffAt ℝ 1 A.q y ∧ ContDiffAt ℝ 1 A.c y ∧
    ContDiffAt ℝ 1 A.e y ∧ ContDiffAt ℝ 1 A.det y := by
  have hp := (A.smooth_p ha hk).of_le (m:=1) (by norm_num)
  have hq := (A.smooth_q ha hk).of_le (m:=1) (by norm_num)
  have hc : ContDiffAt ℝ 1 A.c y := by
    unfold c
    fun_prop (disch := simp [hk.ne'])
  have he : ContDiffAt ℝ 1 A.e y := by
    unfold e
    fun_prop (disch := norm_num)
  exact ⟨hp,hq,hc,he,(hp.mul he).sub (hq.mul hc)⟩

theorem smooth_dr {x : Jet} (ha : A.a ≠ 0) (hk : 0 < x.1.1.1) :
    ContDiffAt ℝ 1 A.dr x := by
  have low : ContDiffAt ℝ 1 lowRate x := by unfold lowRate; fun_prop
  have h (g : Low → ℝ) (h : ContDiffAt ℝ 2 g x.1) :
      ContDiffAt ℝ 1 (fun z : Jet => fderiv ℝ g z.1 (lowRate z)) x :=
    ((h.fderiv_right (m:=1) (by norm_num)).comp x contDiffAt_fst).clm_apply low
  have hp := h _ (A.smooth_p ha hk)
  have hq := h _ (A.smooth_q ha hk)
  have hr := h _ (A.sr _ hk)
  exact ((hp.mul contDiffAt_snd.fst).add (hq.mul contDiffAt_snd.snd)).add hr

theorem smooth_field {x : Jet} (ha : A.a ≠ 0) (hk : 0 < x.1.1.1)
    (hn : A.det x.1 ≠ 0) : ContDiffAt ℝ 1 A.field x := by
  obtain ⟨hp,hq,hc,he,hd⟩ := A.smooth_system ha hk
  have hr := A.smooth_dr ha hk
  have hh := A.sh x hk
  have h1 := (((hq.comp x contDiffAt_fst).mul hh).sub
    ((he.comp x contDiffAt_fst).mul hr)).div (hd.comp x contDiffAt_fst) hn
  have h2 := (((hc.comp x contDiffAt_fst).mul hr).sub
    ((hp.comp x contDiffAt_fst).mul hh)).div (hd.comp x contDiffAt_fst) hn
  exact (show ContDiffAt ℝ 1 lowRate x by unfold lowRate; fun_prop).prodMk (h1.prodMk h2)


theorem fourth_iff {x : Jet} {z : Pair} (hn : A.det x.1 ≠ 0) :
    z = A.fourth x ↔
      A.p x.1*z.1 + A.q x.1*z.2 + A.dr x = 0 ∧ A.rowH x z = 0 := by
  constructor
  · rintro rfl
    unfold rowH fourth
    dsimp only
    constructor <;> field_simp <;> unfold det <;> ring
  · rintro ⟨h1,h2⟩
    unfold rowH at h2
    have dr := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h1)
    have dh := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h2)
    apply Prod.ext <;> simp only [fourth, dr, dh] <;>
      apply (eq_div_iff hn).mpr <;> unfold det <;> ring

theorem tangent {f : ℝ → Jet} {s : ℝ} {z : Pair}
    (ha : A.a ≠ 0) (hk : 0 < (f s).1.1.1)
    (hf : HasDerivAt f (lowRate (f s),z) s) :
    HasDerivAt (A.rowR ∘ f)
      (A.p (f s).1*z.1 + A.q (f s).1*z.2 + A.dr (f s)) s := by
  have h (g : Low → ℝ) (h : ContDiffAt ℝ 2 g (f s).1) :=
    (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hf.fst
  have h1 := (h _ (A.smooth_p ha hk)).mul hf.snd.fst
  have h2 := (h _ (A.smooth_q ha hk)).mul hf.snd.snd
  convert (h1.add h2).add (h _ (A.sr _ hk)) using 1
  dsimp only [dr, Function.comp_apply]
  ring

theorem equation {f : ℝ → Jet} {s : ℝ} {z : Pair}
    (ha : A.a ≠ 0) (hk : 0 < (f s).1.1.1) (hn : A.det (f s).1 ≠ 0)
    (hf : HasDerivAt f (lowRate (f s),z) s)
    (hr : ∀ᶠ t in 𝓝 s, A.rowR (f t) = 0) (hh : A.rowH (f s) z = 0) :
    HasDerivAt f (A.field (f s)) s := by
  have ht := (A.tangent ha hk hf).unique
    ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq hr)
  have e := (A.fourth_iff hn).mpr ⟨ht,hh⟩
  rw [field,← e]
  exact hf

/-- Both charts retain the same six lower coordinates. In chart true
the retained third derivative is that of shear. -/
def project (b : Bool) (x : Jet) : State := (x.1, if b then x.2.2 else x.2.1)
def pivot (b : Bool) (y : Low) : ℝ := if b then A.p y else A.q y
def lift (b : Bool) (w : State) : Jet := (w.1, if b then
    ((-A.lowR w.1-A.q w.1*w.2)/A.p w.1,w.2)
  else (w.2,(-A.lowR w.1-A.p w.1*w.2)/A.q w.1))
def flow (b : Bool) (w : State) : State := project b (A.field (A.lift b w))
def changeChart (b b' : Bool) (w : State) := project b' (A.lift b w)

theorem project_lift (b : Bool) (w : State) : project b (A.lift b w) = w := by
  cases b <;> rfl

theorem row_lift {b : Bool} {w : State} (hb : A.pivot b w.1 ≠ 0) :
    A.rowR (A.lift b w) = 0 := by
  cases b <;> simp [pivot, rowR, lift] at * <;> field_simp

theorem lift_project {b : Bool} {x : Jet} (hb : A.pivot b x.1 ≠ 0) (hr : A.rowR x = 0) :
    A.lift b (project b x) = x := by
  unfold rowR at hr
  cases b
  · change A.q x.1 ≠ 0 at hb
    exact Prod.ext rfl (Prod.ext rfl ((div_eq_iff hb).mpr (by dsimp [lift,project]; linarith)))
  · change A.p x.1 ≠ 0 at hb
    exact Prod.ext rfl (Prod.ext ((div_eq_iff hb).mpr (by dsimp [lift,project]; linarith)) rfl)

theorem overlap {b b' : Bool} {w : State} (hb : A.pivot b w.1 ≠ 0)
    (hb' : A.pivot b' w.1 ≠ 0) :
    A.lift b' (A.changeChart b b' w) = A.lift b w ∧
    A.changeChart b' b (A.changeChart b b' w) = w := by
  have eq := A.lift_project (x:=A.lift b w) hb' (A.row_lift hb)
  exact ⟨eq,(congrArg (project b) eq).trans (A.project_lift b w)⟩

theorem smooth_lift {b : Bool} {w : State} (ha : A.a ≠ 0) (hk : 0 < w.1.1.1)
    (hb : A.pivot b w.1 ≠ 0) : ContDiffAt ℝ 1 (A.lift b) w := by
  obtain ⟨hp,hq,_⟩ := A.smooth_system ha hk
  have hr := ((A.sr _ hk).of_le (m:=1) (by norm_num)).comp w contDiffAt_fst
  have hp' := hp.comp w contDiffAt_fst
  have hq' := hq.comp w contDiffAt_fst
  cases b
  · exact contDiffAt_fst.prodMk (contDiffAt_snd.prodMk
      ((hr.neg.sub (hp'.mul contDiffAt_snd)).div hq' hb))
  · exact contDiffAt_fst.prodMk
      (((hr.neg.sub (hq'.mul contDiffAt_snd)).div hp' hb).prodMk contDiffAt_snd)

theorem smooth_project (b : Bool) (x : Jet) : ContDiffAt ℝ 1 (project b) x := by
  cases b
  · exact contDiffAt_fst.prodMk contDiffAt_snd.fst
  · exact contDiffAt_fst.prodMk contDiffAt_snd.snd

theorem smooth_flow {b : Bool} {w : State} (ha : A.a ≠ 0) (hk : 0 < w.1.1.1)
    (hn : A.det w.1 ≠ 0) (hb : A.pivot b w.1 ≠ 0) :
    ContDiffAt ℝ 1 (A.flow b) w :=
  (smooth_project b _).comp w ((A.smooth_field (x:=A.lift b w) ha hk hn).comp w
    (A.smooth_lift ha hk hb))

theorem project_deriv (b : Bool) {f : ℝ → Jet} {s : ℝ} {z : Jet}
    (h : HasDerivAt f z s) : HasDerivAt (project b ∘ f) (project b z) s := by
  cases b
  · exact h.fst.prodMk h.snd.fst
  · exact h.fst.prodMk h.snd.snd

theorem pivot_continuous {y : Low} (b : Bool) (ha : A.a ≠ 0) (hk : 0 < y.1.1) :
    ContinuousAt (A.pivot b) y := by
  cases b
  · exact (A.smooth_q ha hk).continuousAt
  · exact (A.smooth_p ha hk).continuousAt

theorem lift_deriv {b : Bool} {s : ℝ} {f : ℝ → State}
    (ha : A.a ≠ 0) (hk : 0 < (f s).1.1.1)
    (hn : A.det (f s).1 ≠ 0) (hb : A.pivot b (f s).1 ≠ 0)
    (hf : HasDerivAt f (A.flow b (f s)) s) :
    HasDerivAt (A.lift b ∘ f) (A.field (A.lift b (f s))) s := by
  let g := A.lift b ∘ f
  let x := A.lift b (f s)
  let y := fderiv ℝ (A.lift b) (f s) (A.flow b (f s))
  have hd : HasDerivAt g y s :=
    ((A.smooth_lift ha hk hb).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s hf
  have he : project b y = project b (A.field x) := by
    have same : project b ∘ g = f := funext (fun t => A.project_lift b (f t))
    have hh := project_deriv b hd
    rw [same] at hh
    exact hh.unique hf
  have low : y.1 = lowRate x := congrArg Prod.fst he
  have hlow : HasDerivAt g (lowRate (g s),y.2) s := by
    change HasDerivAt g (lowRate x,y.2) s
    rw [← low]
    exact hd
  have eqn : ∀ᶠ t in 𝓝 s, A.rowR (g t) = 0 := by
    have near : ContinuousAt (fun t => A.pivot b (f t).1) s :=
      (A.pivot_continuous b ha hk).comp (f:=fun t => (f t).1) hf.continuousAt.fst
    exact (near.eventually_ne hb).mono (fun _ h => A.row_lift h)
  have rel : A.p x.1*y.2.1 + A.q x.1*y.2.2 + A.dr x = 0 :=
    (A.tangent ha hk hlow).unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq eqn)
  have tgt := ((A.fourth_iff (x:=x) hn).mp rfl).1
  have eq : y.2 = A.fourth x := by
    cases b
    · have h1 : y.2.1 = (A.fourth x).1 := congrArg (fun w : State => w.2) he
      refine Prod.ext h1 (mul_left_cancel₀ (show A.q x.1 ≠ 0 from hb) ?_)
      rw [h1] at rel
      linarith
    · have h2 : y.2.2 = (A.fourth x).2 := congrArg (fun w : State => w.2) he
      refine Prod.ext (mul_left_cancel₀ (show A.p x.1 ≠ 0 from hb) ?_) h2
      rw [h2] at rel
      linarith
  rw [eq] at hlow
  exact hlow

theorem transition {b b' : Bool} {s : ℝ} {f : ℝ → State}
    (ha : A.a ≠ 0) (hk : 0 < (f s).1.1.1)
    (hn : A.det (f s).1 ≠ 0) (hb : A.pivot b (f s).1 ≠ 0)
    (hb' : A.pivot b' (f s).1 ≠ 0) (hf : HasDerivAt f (A.flow b (f s)) s) :
    HasDerivAt (A.changeChart b b' ∘ f)
      (A.flow b' (A.changeChart b b' (f s))) s := by
  rw [flow, (A.overlap hb hb').1]
  exact project_deriv b' (A.lift_deriv ha hk hn hb hf)

theorem unique {b : Bool} {s : ℝ} {f g : ℝ → State}
    (ha : A.a ≠ 0) (hk : 0 < (f s).1.1.1)
    (hn : A.det (f s).1 ≠ 0) (hb : A.pivot b (f s).1 ≠ 0)
    (hf : ∀ᶠ t in 𝓝 s, HasDerivAt f (A.flow b (f t)) t)
    (hg : ∀ᶠ t in 𝓝 s, HasDerivAt g (A.flow b (g t)) t)
    (he : f s = g s) : f =ᶠ[𝓝 s] g := by
  obtain ⟨K,U,hu,lip⟩ := (A.smooth_flow ha hk hn hb).exists_lipschitzOnWith
  have hu' : U ∈ 𝓝 (g s) := he ▸ hu
  exact ODE_solution_unique_of_eventually (v:=fun _ => A.flow b) (s:=fun _ => U)
    (Eventually.of_forall fun _ => lip)
    (hf.and (hf.self_of_nhds.continuousAt hu))
    (hg.and (hg.self_of_nhds.continuousAt hu')) he

end Data

variable {Ω : Set V} {B u : Target.Field} {p Ψ : Scalar} (m : Mark Ω B Ψ)

def S := magneticAxisShear B ∘ m.path
def J (s : ℝ) : Pair := (Pivot.k m s,S m s)
def low (s : ℝ) : Low := (J m s,deriv (J m) s,deriv (deriv (J m)) s)
def jet (s : ℝ) : Jet := (low m s,deriv (deriv (deriv (J m))) s)
def top (s : ℝ) : Pair := deriv (deriv (deriv (deriv (J m)))) s
def state (b : Bool) : ℝ → State := Data.project b ∘ jet m

def R (r : Remaining) (s : ℝ) : ℝ := by
  classical
  let c := m.params r
  let f := frame c
  let g := completeLayers c
  exact if h : s ∈ m.interval then curlRow f g.two (jet2 f g) 0 ⟨s,h⟩ else 0

def Y (r : Remaining) (s : ℝ) : ℝ := by
  classical
  let c := m.params r
  let f := frame c
  let g := completeLayers c
  exact if h : s ∈ m.interval then
    curlRow f (g.three (jet2 f g)) (jet3 f g) 2 ⟨s,h⟩ else 0

def H (r : Remaining) (s : ℝ) : ℝ :=
  Y m r s - (Pivot.k m s)^2 * deriv (deriv (R m r)) s / 6

theorem corrected_zero {r : Remaining} (hr : m.CorrectRows r) :
    R m r = 0 ∧ H m r = 0 := by
  have eR : R m r = 0 := by
    funext t
    unfold R
    dsimp only
    split
    · exact hr.1 _
    · rfl
  have eY : Y m r = 0 := by
    funext t
    unfold Y
    dsimp only
    split
    · exact hr.2.1 _
    · rfl
  exact ⟨eR,by funext t; simp [H,eR,eY]⟩

/-- The missing identities are stated with the actual corrected recursion.
No ordinary hypothesis is imposed at the original moving mark. -/
structure Identification (r : Remaining) (A : Data) : Prop where
  a : A.a = m.a
  b : A.b = m.b
  first : ∀ s, Pivot.Ordinary m s → A.rowR (jet m s) = R m r s
  second : ∀ s, Pivot.Ordinary m s → A.rowH (jet m s) (top m s) = H m r s

variable {m} {r : Remaining} {A : Data}
variable (ready : Ready u m)
include ready

theorem analytic_J (s : ℝ) : AnalyticAt ℝ (J m) s :=
  ((ready.analytic s).2.1).prod (ready.analytic s).2.2.2.2

theorem jet_deriv (s : ℝ) :
    HasDerivAt (jet m) (lowRate (jet m s),top m s) s := by
  have h := analytic_J ready s
  exact (h.differentiableAt.hasDerivAt.prodMk
    (h.deriv.differentiableAt.hasDerivAt.prodMk
      h.deriv.deriv.differentiableAt.hasDerivAt)).prodMk
        h.deriv.deriv.deriv.differentiableAt.hasDerivAt

theorem first_pair (s : ℝ) :
    deriv (J m) s = (deriv (Pivot.k m) s,deriv (S m) s) :=
  (((ready.analytic s).2.1.differentiableAt.hasDerivAt.prodMk
    (ready.analytic s).2.2.2.2.differentiableAt.hasDerivAt)).deriv

theorem shear_formula (s : ℝ) :
    (m.a/(Pivot.k m s)^2 - (Pivot.k m s)^2 *
      (m.b + m.a * S m s ^ 2 + deriv (S m) s))/2 = Pivot.g₂ m s := by
  have mem : s ∈ m.interval := by
    unfold Mark.interval
    simp [ready.full]
  have dh : deriv (S m) s = m.a⁻¹ *
      rhs m.a m.b m.lam (Pivot.k m s) (Pivot.W m s) (Pivot.T m s) :=
    (m.shear_deriv ⟨s,mem⟩).deriv
  rw [dh,show Pivot.W m s = m.a*S m s from rfl]
  unfold Pivot.g₂ rhs
  have hk := (Pivot.positive ready s).ne'
  have ha := m.a_ne
  field_simp
  ring

theorem symbols (h : Identification m r A) (s : ℝ) :
    A.p (low m s) = Pivot.P m s ∧ A.q (low m s) = Pivot.Q m s ∧
    A.c (low m s) = Pivot.C m s ∧ A.e (low m s) = Pivot.H m s ∧
    A.det (low m s) = Pivot.Δ m s := by
  have hp : A.p (low m s) = Pivot.P m s := by
    simp only [Data.p,low,first_pair ready,J,h.a]
    rfl
  have hq : A.q (low m s) = Pivot.Q m s := by
    simp only [Data.q,low,first_pair ready,J,h.a,h.b,shear_formula ready]
    rfl
  have hc : A.c (low m s) = Pivot.C m s := by
    rw [Data.c,hp,hq,h.a]
    change -m.a * S m s * (Pivot.k m s)^2 / 6 * Pivot.P m s -
      m.a * Pivot.Q m s / (Pivot.k m s)^3 = _
    simp [Pivot.C,show Pivot.W m s = m.a*S m s from rfl]
  have he : A.e (low m s) = Pivot.H m s := by
    rw [Data.e,hp,hq,h.a]
    change -m.a * S m s * (Pivot.k m s)^2 / 6 * Pivot.Q m s +
      m.a * (Pivot.k m s)^3 * Pivot.P m s / 4 = _
    simp [Pivot.H,show Pivot.W m s = m.a*S m s from rfl]
  exact ⟨hp,hq,hc,he,by rw [Data.det,hp,hq,hc,he]; rfl⟩

theorem eventual_solution (h : Identification m r A) (rows : m.CorrectRows r)
    {s : ℝ} {b : Bool} (ord : Pivot.Ordinary m s) (hb : A.pivot b (low m s) ≠ 0) :
    ∀ᶠ t in 𝓝 s, HasDerivAt (state m b) (A.flow b (state m b t)) t := by
  have ha : A.a ≠ 0 := h.a.symm ▸ m.a_ne
  have ne : ContinuousAt (fun t => A.pivot b (low m t)) s :=
    (A.pivot_continuous b ha (show 0 < (low m s).1.1 from Pivot.positive ready s)).comp
      (f:=low m) (jet_deriv ready s).continuousAt.fst
  have op : IsOpen {t | Pivot.Ordinary m t} := Pivot.ordinary_open ready
  obtain ⟨er,eh⟩ := corrected_zero m rows
  have hr (t : ℝ) (ht : Pivot.Ordinary m t) : A.rowR (jet m t) = 0 :=
    (h.first t ht).trans (congrFun er t)
  filter_upwards [op.mem_nhds ord,ne.eventually_ne hb] with t ht hp
  have det : A.det (low m t) ≠ 0 := by
    rw [(symbols ready h t).2.2.2.2]
    exact (Pivot.ordinary_iff ready t).mp ht
  have loc : ∀ᶠ v in 𝓝 t, A.rowR (jet m v) = 0 :=
    (show ∀ᶠ v in 𝓝 t, Pivot.Ordinary m v from op.mem_nhds ht).mono hr
  have sec : A.rowH (jet m t) (top m t) = 0 := by rw [h.second t ht,eh]; rfl
  have eq := A.equation (f:=jet m) (s:=t) (z:=top m t) ha (Pivot.positive ready t)
    det (jet_deriv ready t) loc sec
  rw [Data.flow,show state m b t = Data.project b (jet m t) from rfl,
    A.lift_project (x:=jet m t) hp (hr t ht)]
  exact Data.project_deriv b eq

private theorem constant_of_local {s : ℝ}
    (he : J m =ᶠ[𝓝 s] fun _ => J m s) :
    (∀ t, Pivot.k m t = Pivot.k m 0) ∧ (∀ t, Pivot.T m t = Pivot.T m 0) := by
  have eq : J m = fun _ => J m s := AnalyticOnNhd.eq_of_frequently_eq (z₀:=s)
    (fun t _ => analytic_J ready t) (fun _ _ => analyticAt_const)
    (he.filter_mono nhdsWithin_le_nhds).frequently
  have eq0 (t : ℝ) : J m t = J m 0 := (congrFun eq t).trans (congrFun eq 0).symm
  have hk (t : ℝ) : Pivot.k m t = Pivot.k m 0 := congrArg Prod.fst (eq0 t)
  have hs : S m = fun _ => S m 0 := funext fun t => congrArg Prod.snd (eq0 t)
  refine ⟨hk,fun t => ?_⟩
  have et := shear_formula ready t
  have e0 := shear_formula ready 0
  unfold Pivot.g₂ at et e0
  rw [hk t,hs,deriv_const] at et
  rw [hs,deriv_const] at e0
  linarith only [et,e0]

theorem nonstationary (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (h : Identification m r A) (rows : m.CorrectRows r)
    {s : ℝ} {b : Bool} (ord : Pivot.Ordinary m s) (hb : A.pivot b (low m s) ≠ 0) :
    A.flow b (state m b s) ≠ 0 := by
  intro hz
  have sol := eventual_solution ready h rows ord hb
  have ha : A.a ≠ 0 := h.a.symm ▸ m.a_ne
  have hn : A.det (low m s) ≠ 0 := by
    rw [(symbols ready h s).2.2.2.2]
    exact (Pivot.ordinary_iff ready s).mp ord
  have cg : ∀ᶠ t in 𝓝 s, HasDerivAt (fun _ => state m b s) (A.flow b (state m b s)) t := by
    rw [hz]
    exact Eventually.of_forall (fun t => hasDerivAt_const t _)
  have eq := A.unique (f:=state m b) (g:=fun _ => state m b s) (b:=b) ha
    (Pivot.positive ready s) hn hb sol cg rfl
  have eJ : J m =ᶠ[𝓝 s] fun _ => J m s :=
    eq.mono (fun _ ht => congrArg (fun x : State => x.1.1) ht)
  obtain ⟨hk,ht⟩ := constant_of_local ready eJ
  exact Pivot.no_helix ready ho he hq hk ht

theorem regular_chart (ho : Domain Ω) (he : Equilibrium Ω B p)
    (hq : StrongQS Ω B p Ψ u) (h : Identification m r A) (rows : m.CorrectRows r)
    {s : ℝ} (ord : Pivot.Ordinary m s) :
    ∃ b : Bool, A.pivot b (low m s) ≠ 0 ∧
      ContDiffAt ℝ 1 (A.flow b) (state m b s) ∧
      (∀ᶠ t in 𝓝 s, HasDerivAt (state m b) (A.flow b (state m b t)) t) ∧
      deriv (state m b) s = A.flow b (state m b s) ∧ A.flow b (state m b s) ≠ 0 := by
  obtain ⟨hp,hq',_,_,hd⟩ := symbols ready h s
  have hn : A.det (low m s) ≠ 0 := hd.symm ▸ (Pivot.ordinary_iff ready s).mp ord
  have ha : A.a ≠ 0 := h.a.symm ▸ m.a_ne
  have chart : ∃ b : Bool, A.pivot b (low m s) ≠ 0 := by
    rcases ord with h1|h2
    · exact ⟨true,show A.p (low m s) ≠ 0 by rw [hp]; exact h1⟩
    · exact ⟨false,show A.q (low m s) ≠ 0 by rw [hq']; exact h2⟩
  obtain ⟨b,hb⟩ := chart
  have hsol := eventual_solution ready h rows ord hb
  exact ⟨b,hb,A.smooth_flow ha (Pivot.positive ready s) hn hb,hsol,
    hsol.self_of_nhds.deriv,nonstationary ready ho he hq h rows ord hb⟩

end QSR.Integration.Ord
