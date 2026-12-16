import QSR.Release2.front_coupling.phase_energy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Convexification on a thin tube around a noncritical level of a physical scalar. -/
noncomputable section
namespace QSR.FrontCarleman
open QSR.LocalJet QSR.Target Smooth Set
open scoped ContDiff Topology
def expScale (t : ℝ) (p : Smooth) : Smooth :=
  ⟨fun x => Real.exp (t*p x), (contDiff_const.mul p.regular).exp⟩

theorem expScale_d (i : Fin 3) (t : ℝ) (p : Smooth) (x : V) :
    D i (expScale t p) x=t*expScale t p x*D i p x := by
  have h := ((p.regular.differentiable (by simp) x).hasFDerivAt.const_mul t).exp
  change fderiv ℝ (fun y => Real.exp (t*p y)) x _=_
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  change _=t*Real.exp (t*p x)*(fderiv ℝ p.value x (basisVec i))
  ring

theorem expScale_dd (i j : Fin 3) (t : ℝ) (p : Smooth) (x : V) :
    D i (D j (expScale t p)) x=
      expScale t p x*(t^2*D i p x*D j p x+t*D i (D j p) x) := by
  have eqn : D j (expScale t p)=cn t*expScale t p*D j p := by
    apply Smooth.mk.injEq .. |>.mpr
    exact funext (expScale_d j t p)
  rw [eqn]; simp only [D_mul,mul_val,D_cn,expScale_d,cn_val]
  ring

def form (p : Smooth) (x v : V) : ℝ := ∑ i,∑ j,D i (D j p) x*v i*v j
def normSq (v : V) : ℝ := ∑ i,(v i)^2
def directional (p : Smooth) (x v : V) : ℝ := ∑ i,D i p x*v i

theorem normSq_pos (v : V) : 0≤normSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem expScale_form (t : ℝ) (s : Smooth) (x v : V) :
    form (expScale t s) x v = expScale t s x*(t^2*(directional s x v)^2+t*form s x v) := by
  simp only [form,directional,Fin.sum_univ_three,expScale_dd]
  ring
theorem expScale_grad (t : ℝ) (s : Smooth) (x : V) :
    gradSq (expScale t s) x=t^2*(expScale t s x)^2*gradSq s x := by
  simp only [gradSq,gradProd,total,add_val,mul_val,expScale_d]; ring

/-- For a phase e^{-λS}, only an upper Hessian bound on S and a lower gradient bound enter
the convexification. The fourth derivative needs an ordinary bound on the chosen compact set. -/
theorem bounds_of_convexification (s : Smooth) {S : Set V} {lam d H K : ℝ}
    (lp : 0<lam) (hn : 0≤H) (strong : 8*lam*H+4≤lam^2*d)
    (submersion : ∀ x∈S, d≤gradSq s x) (shape : ∀ x∈S, ∀ v, form s x v≤H*normSq v)
    (thin : ∀ x∈S, 1/2≤expScale (-lam) s x ∧ expScale (-lam) s x≤2)
    (fourth : ∀ x∈S, lap (lap (expScale (-lam) s)) x≤K) :
    PhaseBounds (expScale (-lam) s) S (lam^2*d/4) (2*lam*H) K := by
  let p := expScale (-lam) s
  have nn (x) : 0≤gradSq s x := by
    simp only [gradSq,gradProd,total_val,mul_val]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have dp : 0<d := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg lam) h,mul_nonneg lp.le hn]
  refine ⟨?_,?_,?_,fourth⟩
  · intro x hx
    rw [expScale_grad]
    have lo := (thin x hx).1
    have lower : 1/4≤(p x)^2 := by nlinarith [sq_nonneg (p x-1/2),show 1/2≤p x from lo]
    nlinarith only [mul_le_mul_of_nonneg_left (submersion x hx) (show 0≤lam^2*(p x)^2 by positivity),
      mul_le_mul_of_nonneg_left lower (show 0≤lam^2*d by positivity)]
  · intro x hx v
    change -(2*lam*H)*normSq v≤form p x v
    rw [show p=expScale (-lam) s from rfl,expScale_form]
    have pos : 0≤p x := (Real.exp_pos _).le
    have upper : p x≤2 := (thin x hx).2
    nlinarith only [mul_le_mul_of_nonneg_left (shape x hx v) (show 0≤p x*lam by positivity),
      mul_le_mul_of_nonneg_right upper (mul_nonneg (mul_nonneg lp.le hn) (normSq_pos v)),
      mul_nonneg (mul_nonneg pos (sq_nonneg lam)) (sq_nonneg (directional s x v))]
  · intro x hx
    let v : V := fun i => D i p x
    have g : normSq v=gradSq p x := by simp only [v,normSq,gradSq,gradProd,total_val,mul_val,pow_two]
    have direct : (directional s x v)^2=gradSq s x*normSq v := by
      simp only [v,p,normSq,directional,gradSq,gradProd,total_val,mul_val,expScale_d,Fin.sum_univ_three]
      ring
    have hh : hess p p p x=form p x v := by simp only [v,form,hess,total_val,mul_val]
    change (2*lam*H+2)*gradSq p x≤hess p p p x
    rw [hh,←g,show form p x v=p x*((-lam)^2*(directional s x v)^2+(-lam)*form s x v) from expScale_form ..,direct]
    have pos : 0≤p x := (Real.exp_pos _).le
    have lo : 1/2≤p x := (thin x hx).1
    have hi : p x≤2 := (thin x hx).2
    have factor : 2*lam*H+2≤p x*lam^2*gradSq s x-p x*lam*H := by
      nlinarith only [strong,mul_le_mul_of_nonneg_right lo (mul_nonneg (sq_nonneg lam) dp.le),
        mul_le_mul_of_nonneg_left (submersion x hx) (mul_nonneg pos (sq_nonneg lam)),
        mul_le_mul_of_nonneg_right hi (mul_nonneg lp.le hn)]
    nlinarith only [mul_le_mul_of_nonneg_right factor (normSq_pos v),
      mul_le_mul_of_nonneg_left (shape x hx v) (mul_nonneg pos lp.le)]

#print axioms bounds_of_convexification
end QSR.FrontCarleman
