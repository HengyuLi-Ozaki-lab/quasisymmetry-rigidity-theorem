import QSR.Release2.front_coordinates.periodic_background
import QSR.Release2.front_coordinates.periodic_marked

noncomputable section
namespace QSR.FrontPeriodic
open QSR.Target QSR.LocalJet QSR.FrontMark QSR.TokamakTaylor QSR.CircleElimination
open QSR.Rotation QSR.RotationVariation QSR.FluxTransport Matrix Set Filter Function Metric
open scoped Topology ContDiff

def coordinates (r₀ l₀ : ℝ) (v : Three) : QSR.TokamakTaylor.Cyl := (v.2.2,v.2.1-r₀,v.1-l₀)

theorem coordinates_smooth (r₀ l₀ : ℝ) : ContDiff ℝ ∞ (coordinates r₀ l₀) :=
  (contDiff_snd.comp contDiff_snd).prodMk
    (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk (contDiff_fst.sub contDiff_const))

theorem centered_open_rectangle {r₀ l₀ ε : ℝ} {p : ℝ×ℝ}
    (h : p∈Ioo (l₀-ε) (l₀+ε) ×ˢ Ioo (r₀-ε) (r₀+ε)) : (p.2-r₀,p.1-l₀)∈ball (0:Plane) ε := by
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_lt,abs_lt]
  obtain ⟨⟨hl,hu⟩,⟨hr,hv⟩⟩ := h
  dsimp only
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

structure Sampling (I J : Set ℝ) (Ω : Set V) where
  E : QSR.TokamakTaylor.Cyl→V
  r₀ : ℝ
  l₀ : ℝ
  smooth : ∀ p∈strip I J, ContDiffAt ℝ ∞ E (coordinates r₀ l₀ p)
  inside : ∀ p∈strip I J, E (coordinates r₀ l₀ p)∈Ω
  per : ∀ p∈I ×ˢ J, Periodic (fun t => E (t,p.2-r₀,p.1-l₀)) 1

def sampling_of_circle {Ω : Set V} {E : QSR.TokamakTaylor.Cyl→V} {ε : ℝ}
    (r₀ l₀ : ℝ) (smooth : ContDiffOn ℝ ∞ E (univ ×ˢ ball 0 ε))
    (inside : ∀ w∈ball (0:Plane) ε, ∀ t, E (t,w)∈Ω) (per : ∀ w, Periodic (fun t => E (t,w)) 1) :
    Sampling (Ioo (l₀-ε) (l₀+ε)) (Ioo (r₀-ε) (r₀+ε)) Ω := {
  E,r₀,l₀
  smooth := fun p hp => smooth.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
    ⟨mem_univ _,centered_open_rectangle (p:=(p.1,p.2.1)) hp⟩)
  inside := fun p hp => inside _ (centered_open_rectangle (p:=(p.1,p.2.1)) hp) _
  per := fun p _ => per (p.2-r₀,p.1-l₀) }

namespace Sampling
variable {I J : Set ℝ} {Ω : Set V} (s : Sampling I J Ω)
def observe (f : Scalar) (sf : ∀ y∈Ω, ContDiffAt ℝ ∞ f y) : LocalLoop 1 I J where
  val v := f (s.E (coordinates s.r₀ s.l₀ v))
  smooth v h := ((sf _ (s.inside v h)).comp _ (s.smooth _ h)).comp _ (coordinates_smooth ..).contDiffAt
  per l hl r hr t := congrArg f (s.per (l,r) ⟨hl,hr⟩ t)

end Sampling

def divide_by_labels {I J : Set ℝ} (f : LocalLoop 1 I J) (g : ℝ×ℝ→ℝ)
    (sg : ∀ v∈I ×ˢ J, ContDiffAt ℝ ∞ g v) (nz : ∀ v∈I ×ˢ J, g v≠0) : LocalLoop 1 I J where
  val p := f.val p/g (labels p)
  smooth p h := (f.smooth p h).div ((sg (labels p) h).comp _ (contDiffAt_fst.prodMk
    (contDiffAt_fst.comp _ contDiffAt_snd))) (nz _ h)
  per l hl r hr t := congrArg (fun z => z/g (l,r)) (f.per l hl r hr t)

private theorem action_smooth {K : Field} {f : Scalar} {x : V}
    (sK : ContDiffAt ℝ ∞ K x) (sf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (act K f) x :=
  (sf.fderiv_right (m:=∞) (by simp)).clm_apply sK

/-- Raw angular traces are the actual rotation variations, sampled through the physical
periodic coordinates. Only the coefficient b and the nonzero g are prescribed locally. -/
def physical_data {I J : Set ℝ} {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u) (a o : V) (sam : Sampling I J Ω)
    (b g : ℝ×ℝ→ℝ) (sb : ∀ z∈I ×ˢ J, ContDiffAt ℝ ∞ b z)
    (sg : ∀ z∈I ×ˢ J, ContDiffAt ℝ ∞ g z) (nz : ∀ z∈I ×ˢ J, g z≠0) : LocalData 1 I J := by
  let X := K a o
  let h := strength B
  let l := totalPressure p B
  let U := corrected X B p
  have sX : ContDiff ℝ ∞ X := (crossCLM a).contDiff.comp (contDiff_id.sub contDiff_const)
  have sB x (hx : x∈Ω) := smoothAt_of_near eq.smoothB (subset_closure hx)
  have sp x (hx : x∈Ω) := smoothAt_of_near eq.smoothP (subset_closure hx)
  have sh x (hx : x∈Ω) : ContDiffAt ℝ ∞ h x :=
    (dotCLM.contDiff.contDiffAt.comp _ (sB x hx)).clm_apply (sB x hx)
  have sl x (hx : x∈Ω) : ContDiffAt ℝ ∞ l x := (contDiffAt_const.mul (sp x hx)).add (sh x hx)
  have sU x (hx : x∈Ω) : ContDiffAt ℝ ∞ U x := by
    have non : h x≠0 := dotProduct_self_eq_zero.not.mpr (eq.nonzero x (subset_closure hx))
    exact (((sB x hx).fderiv_right (m:=∞) (by simp)).clm_apply sX.contDiffAt).sub
      ((sX.contDiffAt.fderiv_right (m:=∞) (by simp)).clm_apply (sB x hx)) |>.add
      (((action_smooth sX.contDiffAt (sp x hx)).div (sh x hx) non).smul (sB x hx))
  exact {
    b,sb
    delta := sam.observe (act X ψ) (fun x hx => action_smooth sX.contDiffAt (smoothAt_of_near qs.flux.smoothFlux (subset_closure hx)))
    s := sam.observe (act X l) (fun x hx => action_smooth sX.contDiffAt (sl x hx))
    innerU := sam.observe (fun x => U x ⬝ᵥ u x) (fun x hx => (dotCLM.contDiff.contDiffAt.comp _ (sU x hx)).clm_apply
      (smoothAt_of_near qs.smoothU (subset_closure hx)))
    transverseU := divide_by_labels (sam.observe (act U l) (fun x hx => action_smooth (sU x hx) (sl x hx))) g sg nz }

#print axioms centered_open_rectangle
#print axioms sampling_of_circle
#print axioms physical_data
end QSR.FrontPeriodic
