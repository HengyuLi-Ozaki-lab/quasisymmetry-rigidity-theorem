import DiskFinish

/-! A variable Cayley rotation of the label plane. Its zero jet is fixed,
its differential is the identity and its quadratic jet adjusts both
first derivatives of the pullback volume independently. -/
noncomputable section
namespace QSR.Integration.Plate.Spin
open QSR.Target QSR.LocalJet QSR.AxisData QSR.Physical QSR.Projection
open QSR.Projection.Gauged QSR.Projection.Gauged.Taylor QSR.FluxTransport
open QSR.Current Set Filter Matrix
open scoped ContDiff Topology

variable {a b : ℝ} {H : Plane →L[ℝ] ℝ}

def lin (a b : ℝ) : Plane →L[ℝ] Plane :=
  ((-a) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (b • ContinuousLinearMap.fst ℝ ℝ ℝ)

def cosC (p t : ℝ) := (1-p*t^2/4)/(1+p*t^2/4)
def sinC (p t : ℝ) := t/(1+p*t^2/4)

def turn (a b : ℝ) (H : Plane →L[ℝ] ℝ) (z : Plane) : Plane :=
  cosC (a*b) (H z) • z + sinC (a*b) (H z) • lin a b z

theorem cs {p : ℝ} (hp : 0 < p) :
    ContDiff ℝ ∞ (cosC p) ∧ ContDiff ℝ ∞ (sinC p) ∧
    HasDerivAt (cosC p) 0 0 ∧ HasDerivAt (sinC p) 1 0 := by
  have den (t : ℝ) : 1 + p*t^2/4 ≠ 0 := by positivity
  have dx := hasDerivAt_id' (0:ℝ)
  have one := hasDerivAt_const (0:ℝ) (1:ℝ)
  have dd := ((dx.pow 2).const_mul p).div_const 4
  refine ⟨?_,?_,?_,?_⟩
  · unfold cosC
    exact ContDiff.div (by fun_prop (disch := intros; norm_num)) (by fun_prop (disch := intros; norm_num)) den
  · unfold sinC
    exact ContDiff.div (by fun_prop (disch := intros; norm_num)) (by fun_prop (disch := intros; norm_num)) den
  · convert (one.sub dd).div (one.add dd) (den 0) using 1
    norm_num
  · convert dx.div (one.add dd) (den 0) using 1
    norm_num

theorem sm (hp : 0 < a*b) : ContDiff ℝ ∞ (turn a b H) :=
  (((cs hp).1.comp H.contDiff).smul contDiff_id).add
    (((cs hp).2.1.comp H.contDiff).smul (lin a b).contDiff)

theorem orig : turn a b H 0 = 0 := by simp [turn]

theorem labels (hp : 0 < a*b) (z : Plane) : quad a b (turn a b H z) = quad a b z := by
  have e (t : ℝ) : cosC (a*b) t ^ 2 + a*b * sinC (a*b) t ^ 2 = 1 := by
    have den : 1 + a*b*t^2/4 ≠ 0 := by positivity
    unfold cosC sinC
    field_simp
    ring
  calc
    quad a b (turn a b H z) =
      (cosC (a*b) (H z) ^ 2 + a*b*sinC (a*b) (H z) ^ 2) * quad a b z := by
        change (b * (cosC (a*b) (H z) * z.1 + sinC (a*b) (H z) * (-a * z.2)) ^ 2 +
          a * (cosC (a*b) (H z) * z.2 + sinC (a*b) (H z) * (b * z.1)) ^ 2) / 2 = _
        unfold quad
        ring
    _ = _ := by rw [e,one_mul]

def col (P : Plane → Plane) (d z : Plane) : Plane := fderiv ℝ P z d

theorem col_smooth {P : Plane → Plane} (hp : ContDiff ℝ ∞ P) (d : Plane) :
    ContDiff ℝ ∞ (col P d) :=
  (hp.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem col_linear {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (A : Plane →L[ℝ] Plane) (d : Plane) :
    col (fun z => f z • A z) d =
      fun z => f z • A d + fderiv ℝ f z d • A z := by
  funext z
  exact DFunLike.congr_fun
    (((hf.differentiable (by simp) z).hasFDerivAt.smul A.hasFDerivAt).fderiv) d

theorem dcol_linear {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (A : Plane →L[ℝ] Plane) (d e : Plane) :
    fderiv ℝ (col (fun z => f z • A z) d) 0 e =
      fderiv ℝ f 0 e • A d + fderiv ℝ f 0 d • A e := by
  rw [col_linear hf]
  have d0 := (hf.differentiable (by simp) 0).hasFDerivAt
  have d1 := (((hf.fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=d))).differentiable (by simp) 0).hasFDerivAt
  have step := (d0.smul (hasFDerivAt_const (𝕜:=ℝ) (A d) (0 : Plane))).add (d1.smul A.hasFDerivAt)
  rw [step.fderiv]
  simp

theorem col_turn (hp : 0 < a*b) (d : Plane) :
    col (turn a b H) d =
      fun z => col (fun w => (cosC (a*b) ∘ H) w • (ContinuousLinearMap.id ℝ Plane) w) d z +
        col (fun w => (sinC (a*b) ∘ H) w • lin a b w) d z := by
  funext z
  have f := (((cs hp).1.comp H.contDiff).smul (ContinuousLinearMap.id ℝ Plane).contDiff).differentiable (by simp) z
  have g := (((cs hp).2.1.comp H.contDiff).smul (lin a b).contDiff).differentiable (by simp) z
  exact DFunLike.congr_fun ((f.hasFDerivAt.add g.hasFDerivAt).fderiv) d

theorem dOrigin (hp : 0 < a*b) (d : Plane) : fderiv ℝ (turn a b H) 0 d = d := by
  change col _ d 0 = _
  rw [col_turn hp, col_linear ((cs hp).1.comp H.contDiff),
    col_linear ((cs hp).2.1.comp H.contDiff)]
  simp [cosC, sinC]

theorem dcol (hp : 0 < a*b) (d e : Plane) :
    fderiv ℝ (col (turn a b H) d) 0 e = H e • lin a b d + H d • lin a b e := by
  rw [col_turn hp]
  have f := (cs hp).1.comp H.contDiff
  have g := (cs hp).2.1.comp H.contDiff
  have df := (col_smooth (f.smul (ContinuousLinearMap.id ℝ Plane).contDiff) d).differentiable (by simp) 0
  have dg := (col_smooth (g.smul (lin a b).contDiff) d).differentiable (by simp) 0
  have dF : HasDerivAt (cosC (a*b)) 0 (H 0) := by rw [map_zero]; exact (cs hp).2.2.1
  have dG : HasDerivAt (sinC (a*b)) 1 (H 0) := by rw [map_zero]; exact (cs hp).2.2.2
  rw [(df.hasFDerivAt.add dg.hasFDerivAt).fderiv, ContinuousLinearMap.add_apply,
    dcol_linear f, dcol_linear g, (dF.comp_hasFDerivAt 0 H.hasFDerivAt).fderiv,
    (dG.comp_hasFDerivAt 0 H.hasFDerivAt).fderiv]
  simp

def jac (P : Plane → Plane) (z : Plane) : ℝ :=
  (col P (1,0) z).1 * (col P (0,1) z).2 - (col P (1,0) z).2 * (col P (0,1) z).1

theorem jac_zero (hp : 0 < a*b) : jac (turn a b H) 0 = 1 := by
  simp [jac, col, dOrigin hp]

theorem jac_smooth {P : Plane → Plane} (hp : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (jac P) :=
  ((col_smooth hp (1,0)).fst.mul (col_smooth hp (0,1)).snd).sub
    ((col_smooth hp (1,0)).snd.mul (col_smooth hp (0,1)).fst)

theorem djac (hp : 0 < a*b) (e : Plane) :
    fderiv ℝ (jac (turn a b H)) 0 e = -a*H (1,0)*e.2 + b*H (0,1)*e.1 := by
  have dx := ((col_smooth (sm (H:=H) hp) (1,0)).differentiable (by simp) 0).hasFDerivAt
  have dy := ((col_smooth (sm (H:=H) hp) (0,1)).differentiable (by simp) 0).hasFDerivAt
  have key := (dx.fst.mul dy.snd).sub (dx.snd.mul dy.fst)
  have zz (d : Plane) : col (turn a b H) d 0 = d := dOrigin hp d
  unfold jac
  rw [key.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, zz, dcol hp]
  simp [lin]
  ring

end QSR.Integration.Plate.Spin
