import QSR.Release2.a3_divergence.physical_cramer
import QSR.Release2.a3.finite_turn

/-! Physical two-label presentations through a common angular factor. The
Cramer denominator is the normalized determinant even on the central face. -/
noncomputable section
namespace QSR.TurnChart
open QSR.LocalJet QSR.Target QSR.FrontCramer QSR.FluxTransport QSR.RotationVariation QSR.FiniteTurn Set Filter
open scoped Topology ContDiff
abbrev Plane := ℝ×ℝ

def radialD (F : Plane→ℝ) (p : Plane) := fderiv ℝ F p (1,0)
def tangentD (F : Plane→ℝ) (p : Plane) := fderiv ℝ F p (0,1)
def coords (ψ t : Scalar) (c : ℝ) (x : V) : Plane := (ψ x-c,t x)
def denominator (T q F W : Plane→ℝ) (u : Plane) := radialD T u*W u-F u*radialD q u

theorem smooth_radial {F : Plane→ℝ} {u : Plane} (s : ContDiffAt ℝ ∞ F u) :
    ContDiffAt ℝ ∞ (radialD F) u :=
  (s.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
theorem smooth_tangent {F : Plane→ℝ} {u : Plane} (s : ContDiffAt ℝ ∞ F u) :
    ContDiffAt ℝ ∞ (tangentD F) u :=
  (s.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

/-- Local physical field values suffice. Smoothness of the two-variable
representatives is needed only at their actual coordinate values. -/
structure Presentation (B : Field) (p ψ t : Scalar) (c : ℝ) (T q : Plane→ℝ) (O : Set V) : Prop where
  op : IsOpen O
  flux : ∀ x∈O,ContDiffAt ℝ ∞ ψ x
  angle : ∀ x∈O,ContDiffAt ℝ ∞ t x
  temperature : ∀ x∈O, ContDiffAt ℝ ∞ T (coords ψ t c x)
  rate : ∀ x∈O,ContDiffAt ℝ ∞ q (coords ψ t c x)
  totalValue : ∀ x∈O,totalPressure p B x=T (coords ψ t c x)
  rateValue : ∀ x∈O,labelQ B p x=q (coords ψ t c x)

theorem coord_derivative {ψ t : Scalar} {c : ℝ} {x : V} (f : Plane→ℝ)
    (sf : ContDiffAt ℝ ∞ f (coords ψ t c x)) (sψ : ContDiffAt ℝ ∞ ψ x) (st : ContDiffAt ℝ ∞ t x) (v : V) :
    fderiv ℝ (f ∘ coords ψ t c) x v=radialD f (coords ψ t c x)*fderiv ℝ ψ x v+
      tangentD f (coords ψ t c x)*fderiv ℝ t x v := by
  have a := ((sψ.differentiableAt (by simp)).hasFDerivAt.sub_const c).prodMk (st.differentiableAt (by simp)).hasFDerivAt
  have h := ((sf.differentiableAt (by simp)).hasFDerivAt.comp x a).fderiv
  let U := fderiv ℝ f (coords ψ t c x)
  change fderiv ℝ (f ∘ coords ψ t c) x=_ at h
  rw [h]
  change U (fderiv ℝ ψ x v,fderiv ℝ t x v)=_
  rw [show (fderiv ℝ ψ x v,fderiv ℝ t x v)=
      (fderiv ℝ ψ x v) • ((1,0):Plane)+(fderiv ℝ t x v) • ((0,1):Plane) by simp,map_add,map_smul,map_smul]
  change _=U (1,0)*fderiv ℝ ψ x v+U (0,1)*fderiv ℝ t x v
  simp only [smul_eq_mul]; ring

def lifts (ψ t : Scalar) (c : ℝ) (T q F W : Plane→ℝ) : Scalar×Scalar :=
  (fun x => W (coords ψ t c x)/denominator T q F W (coords ψ t c x),
   fun x => -F (coords ψ t c x)/denominator T q F W (coords ψ t c x))

theorem cramer_on_neighborhood {B : Field} {p ψ t : Scalar} {c : ℝ}
    {T q F W : Plane→ℝ} {O : Set V} (ch : Presentation B p ψ t c T q O) (j : ℕ)
    (smoothF : ∀ x∈O,ContDiffAt ℝ ∞ F (coords ψ t c x))
    (smoothW : ∀ x∈O,ContDiffAt ℝ ∞ W (coords ψ t c x))
    (angleT : ∀ x∈O,let u:=coords ψ t c x; tangentD T u=u.1^j*F u)
    (angleQ : ∀ x∈O,let u:=coords ψ t c x; tangentD q u=u.1^j*W u)
    {x : V} (hx : x∈O) (nz : denominator T q F W (coords ψ t c x)≠0) :
    let lm := lifts ψ t c T q F W
    ∀ᶠ y in 𝓝 x,ContDiffAt ℝ ∞ lm.1 y ∧ ContDiffAt ℝ ∞ lm.2 y ∧
      CramerAt B p ψ lm.1 lm.2 y := by
  let u := coords ψ t c
  have uc (y : V) (hy : y∈O) : ContDiffAt ℝ ∞ u y := ((ch.flux y hy).sub contDiffAt_const).prodMk (ch.angle y hy)
  have dc (y : V) (hy : y∈O) : ContDiffAt ℝ ∞ (denominator T q F W ∘ u) y :=
    (((smooth_radial (ch.temperature y hy)).mul (smoothW y hy)).sub
      ((smoothF y hy).mul (smooth_radial (ch.rate y hy)))).comp y (uc y hy)
  filter_upwards [ch.op.mem_nhds hx,(dc x hx).continuousAt.eventually_ne nz] with y hy yn
  let l := (lifts ψ t c T q F W).1
  let m := (lifts ψ t c T q F W).2
  refine ⟨((smoothW y hy).comp y (uc y hy)).div (dc y hy) yn,
    ((smoothF y hy).neg.comp y (uc y hy)).div (dc y hy) yn,?_⟩
  have eT : totalPressure p B=ᶠ[𝓝 y] T ∘ u := by
    filter_upwards [ch.op.mem_nhds hy] with u hu using ch.totalValue u hu
  have eQ : labelQ B p=ᶠ[𝓝 y] q ∘ u := by
    filter_upwards [ch.op.mem_nhds hy] with u hu using ch.rateValue u hu
  have h := cramer_reconstruction (T:=radialD T (u y)) (F:=F (u y)) (Q:=radialD q (u y)) (P:=W (u y)) yn
  change l y*radialD T (u y)+m y*radialD q (u y)=1 ∧ l y*F (u y)+m y*W (u y)=0 at h
  apply ContinuousLinearMap.ext; intro v
  change fderiv ℝ ψ y v=l y*fderiv ℝ (totalPressure p B) y v+m y*fderiv ℝ (labelQ B p) y v
  rw [eT.fderiv_eq,eQ.fderiv_eq,coord_derivative T (ch.temperature y hy) (ch.flux y hy) (ch.angle y hy),
    coord_derivative q (ch.rate y hy) (ch.flux y hy) (ch.angle y hy),angleT y hy,angleQ y hy]
  linear_combination -fderiv ℝ ψ y v * h.1 - (u y).1^j*fderiv ℝ t y v * h.2

#print axioms cramer_on_neighborhood
end QSR.TurnChart
