import Point21
import RateBand21

/-! Multiplication of the physical current by the actual exponential phase
and the squared cutoff. The current uses the unsigned flux; the derivative
of the phase carries the orientation. -/
noncomputable section
namespace QSR.DC.Rate
open QSR.Target QSR.LocalJet QSR.FrontCarleman QSR.RotationVariation
open QSR.TransverseFlux QSR.TokamakMeridionalObstruction QSR.GradedFront
open Set Filter
open scoped Topology ContDiff
set_option maxHeartbeats 1200000

variable {Ω W Z : Set V} {B u : Target.Field} {p ψ : Scalar} {x a o w : V}
  {α β s R r l ε : ℝ} {q χ : Smooth}

theorem flux_tangent_rate {f : Scalar} (tangent : act u f x = 0)
    (B : Target.Field) (p ψ : Scalar) (a o : V) :
    act (flux B u p ψ a o) f x =
      pairing B u x * n B u p ψ a o x ^ 2 * act (fluxNormal ψ) f x := by
  unfold act at tangent ⊢
  rw [flux,map_add,map_smul,map_smul,tangent,smul_zero,add_zero,smul_eq_mul]

theorem normal_phase (hf : Flux Ω B p ψ) (ix : x ∈ Ω) (reg : grad ψ x ≠ 0)
    (zo : IsOpen Z) (phase : ∀ y ∈ Z, q y = Real.exp (-l*(orientation ψ w α*(ψ y-ψ w))))
    (xz : x ∈ Z) :
    act (fluxNormal ψ) q.value x = -l * orientation ψ w α * q x := by
  have fe : q.value =ᶠ[𝓝 x] (fun y => Real.exp (-l*(orientation ψ w α*(ψ y-ψ w)))) :=
    (zo.eventually_mem xz).mono fun _ hy => phase _ hy
  have ds := ((smoothAt_of_near hf.smoothFlux (subset_closure ix)).differentiableAt
    (by simp)).hasFDerivAt
  have df := (((ds.sub_const (ψ w)).const_mul (orientation ψ w α)).const_mul (-l)).exp
  have dn : fderiv ℝ ψ x (fluxNormal ψ x) = 1 := first_normal_flux reg
  rw [act,fe.fderiv_eq,df.fderiv,phase x xz]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,dn]
  ring

theorem exp_tag_rate (q : Smooth) (t b : ℝ) (X : Target.Field) (x : V) :
    act X (fun y => Real.exp (t * tag q b y)) x =
      Real.exp (t * tag q b x) * (2 * t) * act X q.value x := by
  have dq := ((q.regular.differentiable (by simp)) x).hasFDerivAt
  have df := (((dq.sub_const b).const_mul 2).const_mul t).exp
  unfold tag act
  rw [df.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem exp_tag_smooth (q : Smooth) (t b : ℝ) :
    ContDiff ℝ ∞ (fun y => Real.exp (t * tag q b y)) :=
  (contDiff_const.mul (contDiff_const.mul (q.regular.sub contDiff_const))).exp

theorem weight_div (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (front : FrontBand Ω B u (signedNormal ψ w α) p ψ a o w α β s R)
    (small : r < R) (prep : PreparedPair Ω W Z B u p ψ a o w l r ε q χ)
    (zo : IsOpen Z) (phase : ∀ y ∈ Z, q y = Real.exp (-l*(orientation ψ w α*(ψ y-ψ w))))
    (hx : x ∈ band Ω ψ w r) (t b : ℝ) :
    divergence (fun y => (Real.exp (t * tag q b y) * χ y ^ 2) • flux B u p ψ a o y) x =
      Real.exp (t * tag q b x) * χ x ^ 2 *
        (divergence (flux B u p ψ a o) x -
          2 * t * l * orientation ψ w α * q x * pairing B u x * n B u p ψ a o x ^ 2) +
      Real.exp (t * tag q b x) * 2 * χ x * act (fluxNormal ψ) χ.value x *
        pairing B u x * n B u p ψ a o x ^ 2 := by
  have dE := (exp_tag_smooth q t b).differentiable (by simp) x
  have dχ := χ.regular.differentiable (by simp) x
  have dF := (flux_smooth he hq (prep.within hx) (prep.regular x hx)
    (front.j_ne small hx) a o).differentiableAt (by simp)
  have nq := normal_phase hq.flux (prep.within hx) (prep.regular x hx) zo phase (prep.second hx)
  rw [div_smul (dE.mul (dχ.pow 2)) dF,mul_rate _ dE (dχ.pow 2),exp_tag_rate,
    square_rate _ dχ,flux_tangent_rate (prep.tangent x hx).2,flux_tangent_rate (prep.generator x),nq]
  ring

end QSR.DC.Rate
