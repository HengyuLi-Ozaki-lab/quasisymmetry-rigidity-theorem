import QSR.Release2.front_residuals.elliptic_physical

noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.FrontCoordinates QSR.FrontPeriodic QSR.FrontInvariant QSR.ProjectedTransport QSR.FrontGreen
open QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.FrontVolume QSR.CircleElimination
open Matrix Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff Interval
open private pack_continuous from QSR.Release2.front_coupling.volume_cells

def ellipticPoint (D : PhysicalBox) (l s t : ℝ) := D.X (unpack.symm (l,s,t))
def testLap (u : Fin 3→Smooth) := total fun i => lapSq (u i)
def testLower (u : Fin 3→Smooth) (v : Smooth) :=
  total (fun i => FrontCarleman.square (u i))+total (fun i => gradSq (u i))+FrontCarleman.square v

theorem smooth_lap_is_laplacian (g : Smooth) (x : V) : lap g x=tokamakLaplacian g.value x := by
  rw [lap,total_val,tokamakLaplacian]
  apply Finset.sum_congr rfl
  intro i _
  let A := ContinuousLinearMap.apply ℝ ℝ (basisVec i)
  have sm := (g.regular.contDiffAt.fderiv_right (m:=∞) (by simp)).differentiableAt (x:=x) (by simp)
  have h := (A.hasFDerivAt.comp x sm.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h (basisVec i)

theorem smooth_grad_sq (g : Smooth) (x : V) : gradSq g x=spatial g x := by
  change total (fun i => D i g*D i g) x=_
  rw [total_val,spatial_sum]
  exact Finset.sum_congr rfl fun i _ => (pow_two _).symm

theorem testLower_eval (u : Fin 3→Smooth) (v : Smooth) (x : V) :
    testLower u v x=physicalFirst (fun z i => u i z) x+(v x)^2 := by
  simp only [testLower,add_val,total_val,FrontCarleman.square,mul_val,smooth_grad_sq,physicalFirst,Finset.sum_add_distrib,pow_two]

theorem testLap_eval (u : Fin 3→Smooth) (x : V) :
    testLap u x=lapMass (fun z i => u i z) x := by
  simp only [testLap,total_val,lapSq,FrontCarleman.square,mul_val,smooth_lap_is_laplacian,lapMass,pow_two]

theorem tests_of_physical_germ {u : Fin 3→Smooth} {U : Field} {x : V}
    (germ : ∀ i : Fin 3,(u i).value =ᶠ[𝓝 x] (fun z => U z i)) :
    testLap u x=lapMass U x ∧ physicalFirst (fun z i => u i z) x=physicalFirst U x := by
  rw [testLap_eval]
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    have d := ((germ i).fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
    simp only [tokamakLaplacian,d]
  · apply Finset.sum_congr rfl
    intro i _
    have zero := (germ i).self_of_nhds
    have one := (germ i).fderiv_eq (𝕜:=ℝ)
    change (u i x)^2+(grad (u i).value x ⬝ᵥ grad (u i).value x)=(U x i)^2+(grad (fun z => U z i) x ⬝ᵥ grad (fun z => U z i) x)
    have eg : grad (u i).value x=grad (fun z => U z i) x := funext (fun j => DFunLike.congr_fun one (basisVec j))
    rw [zero,eg]

theorem testLower_nonneg (u : Fin 3→Smooth) (v : Smooth) (x : V) : 0≤testLower u v x := by
  rw [testLower_eval]
  exact add_nonneg (Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (spatial_nonneg _ _)) (sq_nonneg _)

private theorem eval_lhs (τ : ℝ) (φ : Smooth) (u : Fin 3→Smooth) (x : V) :
    layerDensity τ φ u lapSq x=Real.exp (τ*φ x)^2*testLap u x := by
  simp only [layerDensity,density,FrontCarleman.square,total_val,mul_val,expScale,testLap,←Finset.mul_sum,pow_two]

private theorem eval_rhs (τ : ℝ) (φ : Smooth) (u : Fin 3→Smooth) (v e : Smooth) (x : V) :
    (lowerDensity τ φ u v+density τ φ (FrontCarleman.square e)) x=Real.exp (τ*φ x)^2*(testLower u v x+(e x)^2) := by
  simp only [lowerDensity,layerDensity,density,testLower,FrontCarleman.square,add_val,mul_val,total_val,←Finset.mul_sum,
    expScale,pow_two,mul_add]

theorem slice_comparison (D : PhysicalBox) (per : D.period=1) (t : ℝ) (F G : Smooth) {k : ℝ}
    (circles : ∀ s∈Icc D.r₀ D.r₁, (∫ θ in (0:ℝ)..1,F (ellipticPoint D t s θ))≤
      k*(∫ θ in (0:ℝ)..1,G (ellipticPoint D t s θ))) : D.slice F t≤k*D.slice G t := by
  have cm (W : Smooth) : Continuous (fun q : ℝ×ℝ => W (ellipticPoint D t q.1 q.2)) :=
    W.regular.continuous.comp (D.continuous.comp (pack_continuous.comp (continuous_const.prodMk continuous_id)))
  have cont (W : Smooth) : Continuous (fun s : ℝ => ∫ θ in (0:ℝ)..1,W (ellipticPoint D t s θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (cm W) 0 1
  change (∫ s in Icc D.r₀ D.r₁,∫ θ in (0:ℝ)..D.period,F (ellipticPoint D t s θ))≤
    k*(∫ s in Icc D.r₀ D.r₁,∫ θ in (0:ℝ)..D.period,G (ellipticPoint D t s θ))
  rw [per,←MeasureTheory.integral_const_mul]
  exact setIntegral_mono_on ((cont F).continuousOn.integrableOn_compact isCompact_Icc)
    (((continuous_const (y:=k)).mul (cont G)).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc circles

/-- The same compact error envelope can subsequently be enlarged to account for
the transport row. Its threshold is fixed before the Carleman parameter. -/
theorem elliptic_first_source {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
    {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}
    (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {h : ℝ} (hp : 0<h) (band : h<f.b/2) (D : PhysicalBox) (per : D.period=1)
    (labelRange : Icc D.l₀ D.l₁ ⊆ Icc (-h) h) (fluxRange : Icc D.r₀ D.r₁ ⊆ Icc (-h) h)
    (mapEq : ∀ l∈Icc D.l₀ D.l₁,∀ s∈Icc D.r₀ D.r₁,∀ t∈Icc (0:ℝ) 1,
      ellipticPoint D l s t=periodicPosition F H (t,s,l))
    (φ : Smooth) (level : ℝ→ℝ→ℝ) (invariant : ∀ l∈Icc D.l₀ D.l₁,∀ s∈Icc D.r₀ D.r₁,
      ∀ t∈Icc (0:ℝ) 1,φ (ellipticPoint D l s t)=level l s)
    (u : Fin 3→Smooth) (v : Smooth) (edge : ℝ)
    (core : ∀ l∈Icc D.l₀ D.l₁,∀ s∈Icc D.r₀ D.r₁,edge<level l s → ∀ t∈Icc (0:ℝ) 1,
      (∀ i : Fin 3,(u i).value =ᶠ[𝓝 (ellipticPoint D l s t)] (fun z => corrected (K a o) B p z i)) ∧
      v (ellipticPoint D l s t)=(f.data (totalPressure p B y+l)).vel zero_lt_one (ψ y+s,t)) :
    ∃ k≥1, ∃ M≥0, ∀ e : Smooth,
      (∀ l∈Icc D.l₀ D.l₁,∀ s∈Icc D.r₀ D.r₁,level l s≤edge → ∀ t∈Icc (0:ℝ) 1,M≤e (ellipticPoint D l s t)^2) →
      ∀ τ : ℝ,∀ l∈Icc D.l₀ D.l₁, D.slice (layerDensity τ φ u lapSq) l≤
        k*D.slice (lowerDensity τ φ u v+density τ φ (FrontCarleman.square e)) l := by
  let A := Icc D.l₀ D.l₁ ×ˢ (Icc D.r₀ D.r₁ ×ˢ Icc (0:ℝ) 1)
  let X := fun q : Labels => D.X (unpack.symm q)
  have bound := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
    (s:=A) (((testLap u).regular.continuous.comp (D.continuous.comp pack_continuous)).continuousOn)
  obtain ⟨M,mcap⟩ := bound
  obtain ⟨C,cp,real⟩ := actual_elliptic_circles f dom eq qs hp band
  let k := max 1 C
  have kp : 1≤k := le_max_left _ _
  refine ⟨k,kp,max 0 M,le_max_left ..,?_⟩
  intro e low τ l hl
  apply slice_comparison D per
  intro s hs
  let x := ellipticPoint D l s
  let E := periodicPosition F H
  let U := corrected (K a o) B p
  let P := fun t => physicalPoint F H (ψ y) (totalPressure p B y) (totalPressure p B y+l) (ψ y+s) t
  have matchX (t : ℝ) (mt : t∈Icc (0:ℝ) 1) : x t=P t := by simpa only [P,physicalPoint,place,add_sub_cancel_left] using mapEq l hl s hs t mt
  have cx : Continuous x := D.continuous.comp (pack_continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  let L : Angle := ⟨fun t => testLap u (x t),(testLap u).regular.continuous.comp cx⟩
  let G : Angle := ⟨fun t => testLower u v (x t),(testLower u v).regular.continuous.comp cx⟩
  let Z : Angle := ⟨fun t => (e (x t))^2,(e.regular.continuous.comp cx).pow 2⟩
  have nz : 0≤ angleIntegral Z := positive_integral Z fun t _ => sq_nonneg (e (x t))
  have ng : 0≤ angleIntegral G := positive_integral _ fun t _ => testLower_nonneg u v (x t)
  have strips : angleIntegral L≤k*angleIntegral (G+Z) := by
    rw [angleIntegral_add]
    by_cases high : edge<level l s
    · have ls : totalPressure p B y+l∈Icc (totalPressure p B y-h) (totalPressure p B y+h) := by
        obtain ⟨lo,hi⟩ := labelRange hl
        constructor <;> linarith
      have ss : ψ y+s∈Icc (ψ y-h) (ψ y+h) := by obtain ⟨lo,hi⟩ := fluxRange hs; constructor <;> linarith
      have original := real _ ls _ ss
      have tt (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := core l hl s hs high t ht
      have actual (t : ℝ) (ht : t∈Icc (0:ℝ) 1) := tests_of_physical_germ (tt t ht).1
      have left : angleIntegral L=(∫ t in (0:ℝ)..1,lapMass U (P t)) := by
        apply intervalIntegral.integral_congr
        intro t h
        have m : t∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (zero_le_one : (0:ℝ)≤1)] using h
        exact (actual t m).1.trans (congrArg (lapMass U) (matchX t m))
      have right : angleIntegral G=(∫ t in (0:ℝ)..1,physicalFirst U (P t)+((f.data (totalPressure p B y+l)).vel zero_lt_one (ψ y+s,t))^2) := by
        apply intervalIntegral.integral_congr
        intro t h
        have m : t∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (zero_le_one : (0:ℝ)≤1)] using h
        change testLower u v (x t)=_
        rw [testLower_eval,(actual t m).2,(tt t m).2]
        exact congrArg (fun z => physicalFirst U z+_) (matchX t m)
      have raw : angleIntegral L≤C*angleIntegral G := by rw [left,right]; exact original
      exact raw.trans (mul_le_mul (le_max_right 1 C) (le_add_of_nonneg_right nz) ng (by linarith))
    · have a : angleIntegral L≤ angleIntegral Z := angleIntegral_mono fun t ht => by
        have cap := mcap (l,s,t) (show (l,s,t)∈A from ⟨hl,hs,ht⟩)
        exact (le_abs_self (L t)).trans ((cap.trans (le_max_right 0 M)).trans (low _ hl _ hs (le_of_not_gt high) _ ht))
      exact a.trans (by nlinarith only [ng,nz,mul_nonneg (sub_nonneg.mpr kp) (add_nonneg ng nz)])
  let W := Real.exp (τ*level l s)^2
  have weightL : (∫ t in (0:ℝ)..1,layerDensity τ φ u lapSq (x t))=W*angleIntegral L := by
    rw [←angleIntegral_dbl]
    apply intervalIntegral.integral_congr
    intro t ht
    have m : t∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (zero_le_one : (0:ℝ)≤1)] using ht
    calc
      _=Real.exp (τ*φ (x t))^2*(testLap u (x t)) := eval_lhs ..
      _=_ := congrArg (fun z => Real.exp (τ*z)^2*(testLap u (x t))) (invariant l hl s hs t m)
  have weightR : (∫ t in (0:ℝ)..1,(lowerDensity τ φ u v+density τ φ (FrontCarleman.square e)) (x t))=W*angleIntegral (G+Z) := by
    rw [←angleIntegral_dbl]
    apply intervalIntegral.integral_congr
    intro t ht
    have m : t∈Icc (0:ℝ) 1 := by simpa [uIcc_of_le (zero_le_one : (0:ℝ)≤1)] using ht
    calc
      _=Real.exp (τ*φ (x t))^2*(testLower u v (x t)+e (x t)^2) := eval_rhs ..
      _=_ := congrArg (fun z => Real.exp (τ*z)^2*(testLower u v (x t)+e (x t)^2)) (invariant l hl s hs t m)
  rw [weightL,weightR]
  have wp : 0≤W := sq_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_left strips wp]

#print axioms elliptic_first_source
end QSR.FrontResidual
