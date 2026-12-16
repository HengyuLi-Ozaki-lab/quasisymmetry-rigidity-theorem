import QSR.Release2.front_residuals.elliptic_trace

noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.FrontCoordinates QSR.FrontPeriodic QSR.FrontInvariant QSR.ProjectedTransport
open QSR.CircleElimination QSR.TokamakTaylor QSR.FrontGreen T1SecondOrderNorms
open Matrix Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff Interval
abbrev Angle := C(ℝ,ℝ)
def angleIntegral (f : Angle) : ℝ := ∫ t in (0:ℝ)..1, f t
def dbl (c : ℝ) (f : Angle) : Angle := (ContinuousMap.const ℝ c)*f
def angleSquare (f : Angle) : Angle := f*f

theorem angleIntegral_mono {u v : Angle} (h : ∀ t∈Icc (0:ℝ) 1, u t≤v t) : angleIntegral u≤ angleIntegral v :=
  intervalIntegral.integral_mono_on zero_le_one (u.continuous.intervalIntegrable ..) (v.continuous.intervalIntegrable ..) h
theorem positive_integral (f : Angle) (h : ∀ t∈Icc (0:ℝ) 1,0≤f t) : 0≤ angleIntegral f :=
  intervalIntegral.integral_nonneg zero_le_one h
theorem positive_square (f : Angle) : 0≤ angleIntegral (angleSquare f) := positive_integral _ fun t _ => mul_self_nonneg (f t)
theorem angleIntegral_add (u v : Angle) : angleIntegral (u+v)=angleIntegral u+angleIntegral v :=
  intervalIntegral.integral_add (u.continuous.intervalIntegrable ..) (v.continuous.intervalIntegrable ..)
theorem angleIntegral_dbl (c : ℝ) (u : Angle) : angleIntegral (dbl c u)=c*angleIntegral u :=
  intervalIntegral.integral_const_mul ..
theorem angleIntegral_sum (u : Fin 3→Angle) : angleIntegral (∑ i,u i)=∑ i,angleIntegral (u i) := by
  simp only [Fin.sum_univ_three,angleIntegral_add]
theorem angle_apply_sum (u : Fin 3→Angle) (z : ℝ) : (∑ i,u i) z=∑ i,u i z := by
  simp only [Fin.sum_univ_three,ContinuousMap.add_apply]

structure ScalarTrace where
  val : Angle
  physGrad : Angle
  lap : Angle
  dt : Angle
  dr : Angle
  dl : Angle

def ScalarTrace.first (g : ScalarTrace) := angleSquare g.val+g.physGrad
def ScalarTrace.chartFirst (g : ScalarTrace) := angleSquare g.val+angleSquare g.dt+angleSquare g.dr+angleSquare g.dl

def mkTrace {E : QSR.TokamakTaylor.Cyl→V} (w : Plane) (g : Scalar)
    (field : ∀ t : ℝ, ContDiffAt ℝ ∞ g (E (t,w)))
    (chart : ∀ t : ℝ, ContDiffAt ℝ ∞ E (t,w)) : ScalarTrace := by
  let z := fun t : ℝ => (t,w)
  have sz : ContDiff ℝ ∞ z := contDiff_id.prodMk contDiff_const
  let X := E ∘ z
  have sx (t : ℝ) : ContDiffAt ℝ ∞ X t := (chart t).comp t sz.contDiffAt
  have sm (f : Scalar) (smooth : ∀ t : ℝ, ContDiffAt ℝ ∞ f (X t)) : Continuous (f ∘ X) :=
    continuous_iff_continuousAt.mpr fun t => (smooth t).continuousAt.comp (sx t).continuousAt
  let df := fun t : ℝ => fderiv ℝ (g ∘ E) (z t)
  have sdf : Continuous df := continuous_iff_continuousAt.mpr fun t =>
    ((((field t).comp (z t) (chart t)).fderiv_right (m:=∞) (by simp)).continuousAt.comp sz.continuous.continuousAt)
  let entry (v : QSR.TokamakTaylor.Cyl) : Angle := ⟨fun t => df t v,sdf.clm_apply continuous_const⟩
  refine ⟨⟨g ∘ X,sm g field⟩,⟨spatial g ∘ X,sm _ ?_⟩,⟨tokamakLaplacian g ∘ X,sm _ ?_⟩,
    entry (1,0,0),entry (0,1,0),entry (0,0,1)⟩
  · intro t
    have v := (field t).fderiv_right (m:=∞) (by simp)
    have gg := coordGradient.contDiff.contDiffAt.comp (X t) v
    exact (dotCLM.contDiff.contDiffAt.comp (X t) gg).clm_apply gg
  · intro t
    exact ContDiffAt.sum fun _ _ => ((((field t).fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞)
      (by simp)).clm_apply contDiffAt_const).clm_apply contDiffAt_const

private theorem compare_integrated {U : Fin 3→ScalarTrace} {δ : ScalarTrace} {v : Angle} {C N L : ℝ}
    (cp : 0≤C) (jp : 1≤N) (lp : 0≤L)
    (positive : ∀ i t, 0≤(U i).physGrad t)
    (ell : ∀ t∈Icc (0:ℝ) 1,∀ i, ((U i).lap t)^2≤C*((∑ j,(U j).first t)+δ.first t))
    (jets : ∀ t∈Icc (0:ℝ) 1, δ.physGrad t≤N*((δ.dt t)^2+(δ.dr t)^2+(δ.dl t)^2) ∧
      ∀ i, ((U i).dr t)^2+((U i).dt t)^2≤N*(U i).physGrad t)
    (recovered : angleIntegral (angleSquare δ.val)+angleIntegral (angleSquare δ.dr)+angleIntegral (angleSquare δ.dt)+angleIntegral (angleSquare δ.dl)≤
      L*(angleIntegral (angleSquare v)+(∑ i,(angleIntegral (angleSquare (U i).val)+angleIntegral (angleSquare (U i).dr)))+
        ∑ i,angleIntegral (angleSquare (U i).dt))) :
    ∑ i,angleIntegral (angleSquare (U i).lap)≤(3*C*(1+N^2*L))*
      (angleIntegral (∑ i,(U i).first)+angleIntegral (angleSquare v)) := by
  let u := ∑ i,(U i).first
  let rhs := angleIntegral u+angleIntegral (angleSquare v)
  have up : 0≤ angleIntegral u := positive_integral _ fun t _ => by
    change 0≤(∑ i,(U i).first) t
    rw [angle_apply_sum]
    exact Finset.sum_nonneg fun i _ => add_nonneg (mul_self_nonneg _) (positive i t)
  have vn := positive_square v
  have hδ : angleIntegral δ.first≤N*(angleIntegral (angleSquare δ.val)+angleIntegral (angleSquare δ.dr)+angleIntegral (angleSquare δ.dt)+angleIntegral (angleSquare δ.dl)) := by
    have q := angleIntegral_mono (u:=δ.first) (v:=dbl N (angleSquare δ.val+angleSquare δ.dr+angleSquare δ.dt+angleSquare δ.dl)) (by
      intro t ht
      change (δ.val t)*(δ.val t)+δ.physGrad t≤N*((δ.val t)*(δ.val t)+(δ.dr t)*(δ.dr t)+(δ.dt t)*(δ.dt t)+(δ.dl t)*(δ.dl t))
      nlinarith only [(jets t ht).1,mul_nonneg (sub_nonneg.mpr jp) (sq_nonneg (δ.val t))])
    simpa only [angleIntegral_add,angleIntegral_dbl] using q
  have ui (i : Fin 3) : angleIntegral (angleSquare (U i).val)+angleIntegral (angleSquare (U i).dr)+angleIntegral (angleSquare (U i).dt)≤N*angleIntegral (U i).first := by
    have z := angleIntegral_mono (u:=angleSquare (U i).val+angleSquare (U i).dr+angleSquare (U i).dt) (v:=dbl N (U i).first) (by
      intro t ht
      change _+_+_≤N*((U i).val t*(U i).val t+(U i).physGrad t)
      simp only [angleSquare,ContinuousMap.mul_apply]
      nlinarith only [(jets t ht).2 i,mul_nonneg (sub_nonneg.mpr jp) (sq_nonneg ((U i).val t))])
    simpa only [angleIntegral_add,angleIntegral_dbl] using z
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => ui i
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←angleIntegral_sum (fun i => (U i).first)] at sum
  have into : angleIntegral (angleSquare v)+(∑ i,(angleIntegral (angleSquare (U i).val)+angleIntegral (angleSquare (U i).dr)))+
      ∑ i,angleIntegral (angleSquare (U i).dt)≤N*rhs := by
    dsimp only [rhs,u]
    nlinarith only [sum,mul_nonneg (sub_nonneg.mpr jp) vn]
  have nd : angleIntegral δ.first≤N*(L*(N*rhs)) := hδ.trans (mul_le_mul_of_nonneg_left
    (recovered.trans (mul_le_mul_of_nonneg_left into lp)) (by linarith))
  have each (i : Fin 3) : angleIntegral (angleSquare (U i).lap)≤C*(angleIntegral u+angleIntegral δ.first) := by
    have q := angleIntegral_mono (u:=angleSquare (U i).lap) (v:=dbl C (u+δ.first)) (by
      intro t ht
      change (U i).lap t*(U i).lap t≤C*((∑ j,(U j).first) t+δ.first t)
      rw [angle_apply_sum,←pow_two]
      exact ell t ht i)
    simpa only [angleIntegral_add,angleIntegral_dbl] using q
  have all := Finset.sum_le_sum (s:=Finset.univ) fun i _ => each i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at all
  change _≤3*C*(1+N^2*L)*rhs
  have ur : angleIntegral u≤rhs := le_add_of_nonneg_right vn
  exact all.trans (by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add ur nd) cp])

end QSR.FrontResidual
