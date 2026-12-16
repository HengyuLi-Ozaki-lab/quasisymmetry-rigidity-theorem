import LeadModel

/-! Differentiation of the actual first row twice. Y can be checked directly
without differentiating the recursive obstruction inside it. -/

noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet
open scoped ContDiff

def axisModel (choice : SecondModel) {Ω : Set V} {B : Target.Field} {Ψ : Scalar}
    (m : Mark Ω B Ψ) (r : Remaining) := model choice m.a m.b m.lam r

variable (A : Data)

def dp (x : Jet) := fderiv ℝ A.p x.1 (lowRate x)
def dq (x : Jet) := fderiv ℝ A.q x.1 (lowRate x)
def rOne (x : Jet) (z : Pair) := A.p x.1*z.1 + A.q x.1*z.2 + A.dr x
def rTwo (x : Jet) (z w : Pair) :=
  A.p x.1*w.1 + A.q x.1*w.2 + dp A x*z.1 + dq A x*z.2 +
    fderiv ℝ A.dr x (lowRate x,z)

def e₁ : Pair := (1,0)
def e₂ : Pair := (0,1)

def verticalP (x : Jet) := dp A x + fderiv ℝ A.dr x (0,e₁)
def verticalQ (x : Jet) := dq A x + fderiv ℝ A.dr x (0,e₂)
def rBase (x : Jet) := fderiv ℝ A.dr x (lowRate x,0)

theorem expansion (x : Jet) (z w : Pair) :
    rTwo A x z w = A.p x.1*w.1 + A.q x.1*w.2 +
      verticalP A x*z.1 + verticalQ A x*z.2 + rBase A x := by
  have dir : (lowRate x,z) = (lowRate x,(0:Pair)) +
      z.1 • ((0:Low),e₁) + z.2 • ((0:Low),e₂) := by
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp [e₁,e₂]
  unfold rTwo
  rw [dir,map_add,map_add,map_smul,map_smul]
  simp only [smul_eq_mul,verticalP,verticalQ,rBase]
  ring

def expectedY (x : Jet) (z w : Pair) :=
  let k2 := x.1.1.1^2/6
  k2*(A.p x.1*w.1 + A.q x.1*w.2) +
    (A.c x.1+k2*verticalP A x)*z.1 + (A.e x.1+k2*verticalQ A x)*z.2 +
    (A.lowH x + k2*rBase A x)

theorem expectedY_eq (x : Jet) (z w : Pair) :
    expectedY A x z w = A.rowH x z + x.1.1.1^2 * rTwo A x z w / 6 := by
  rw [expansion]
  unfold expectedY Data.rowH
  ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (choice : SecondModel) (r : Remaining) (h : Ready u m)

def fifth (m : Mark Ω B Ψ) : ℝ → Pair := deriv (top m)

theorem smooth_lowR (c : Coeff) {y : Low} (hk : k y ≠ 0) :
    ContDiffAt ℝ 3 (measuredR c) y := by
  unfold measuredR
  split
  · exact contDiffAt_const
  · rename_i ha
    have t := ((sm_total ha hk).fderiv_right (m:=3) (by decide)).clm_apply
      (sm_shift.of_le (m:=3) (by decide))
    exact ((sm_remainder ha hk).of_le (m:=3) (by decide)).add t

theorem smooth_dr₂ {x : Jet} (ha : A.a ≠ 0) (hk : 0 < x.1.1.1)
    (hl : ContDiffAt ℝ 3 A.lowR x.1) : ContDiffAt ℝ 2 A.dr x := by
  have hp : ContDiffAt ℝ 3 A.p x.1 := by
    unfold Data.p
    fun_prop (disch := simp [ha,hk.ne'])
  have hq : ContDiffAt ℝ 3 A.q x.1 := by
    unfold Data.q
    fun_prop (disch := simp [ha,hk.ne'])
  have sm : ContDiffAt ℝ 2 lowRate x := by unfold lowRate; fun_prop
  have d (g : Low → ℝ) (h : ContDiffAt ℝ 3 g x.1) :
      ContDiffAt ℝ 2 (fun z : Jet => fderiv ℝ g z.1 (lowRate z)) x :=
    ((h.fderiv_right (m:=2) (by norm_num)).comp x contDiffAt_fst).clm_apply sm
  exact (((d _ hp).mul contDiffAt_snd.fst).add ((d _ hq).mul contDiffAt_snd.snd)).add
    (d _ hl)

theorem expected_smooth {x : Jet} (ha : A.a ≠ 0) (hk : 0 < x.1.1.1)
    (hl : ContDiffAt ℝ 3 A.lowR x.1) :
    ContDiffAt ℝ 1 (fun y : Jet => A.lowH y + y.1.1.1^2/6*rBase A y) x := by
  have z : ContDiffAt ℝ 1 (fun y => (lowRate y,(0:Pair))) x := by unfold lowRate; fun_prop
  have t := ((smooth_dr₂ A ha hk hl).fderiv_right (m:=1) (by norm_num)).clm_apply z
  have k : ContDiffAt ℝ 1 (fun y : Jet => y.1.1.1^2/6) x := by
    fun_prop (disch := norm_num)
  exact (A.sh x hk).add (k.mul t)

include h

theorem first_rate (s : ℝ) :
    HasDerivAt (R m r) (rOne (axisModel choice m r) (jet m s) (top m s)) s := by
  have eq : R m r = (axisModel choice m r).rowR ∘ jet m :=
    funext fun s => (actual choice r h s).symm
  rw [eq]
  exact (axisModel choice m r).tangent m.a_ne (Pivot.positive h s) (jet_deriv h s)

theorem second_rate (s : ℝ) :
    HasDerivAt (deriv (R m r))
      (rTwo (axisModel choice m r) (jet m s) (top m s) (fifth m s)) s := by
  let A := axisModel choice m r
  have eq : deriv (R m r) = fun t => rOne A (jet m t) (top m t) :=
    funext fun t => (first_rate choice r h t).deriv
  have ha : A.a ≠ 0 := m.a_ne
  have hk : 0 < (jet m s).1.1.1 := Pivot.positive h s
  have x := jet_deriv h s
  have v : HasDerivAt (top m) (fifth m s) s :=
    (analytic_J h s).deriv.deriv.deriv.deriv.differentiableAt.hasDerivAt
  have pp := ((A.smooth_p ha hk).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s x.fst
  have qq := ((A.smooth_q ha hk).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s x.fst
  have rr := ((A.smooth_dr ha hk).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s x
  have dt := ((pp.mul v.fst).add (qq.mul v.snd)).add rr
  rw [eq]
  refine dt.congr_deriv ?_
  dsimp only [A,rTwo,dp,dq,Function.comp_apply]
  ring

theorem identity_iff (s : ℝ) :
    (axisModel choice m r).rowH (jet m s) (top m s) = H m r s ↔
    Y m r s = expectedY (axisModel choice m r) (jet m s) (top m s) (fifth m s) := by
  rw [H,(second_rate choice r h s).deriv,expectedY_eq]
  have key : (jet m s).1.1.1 = Pivot.k m s := rfl
  rw [key]
  exact eq_sub_iff_add_eq.trans eq_comm

end QSR.Integration.Ord.Lead
