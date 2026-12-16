import QSR.Release2.front_residuals.elliptic_circle

noncomputable section
namespace QSR.FrontResidual
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.FluxTransport
open QSR.FrontCoordinates QSR.FrontPeriodic QSR.FrontInvariant QSR.ProjectedTransport
open QSR.CircleElimination QSR.TokamakTaylor QSR.FrontGreen T1SecondOrderNorms
open Matrix Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff Interval
open private compare_integrated from QSR.Release2.front_residuals.elliptic_circle

def lapMass (U : Field) (x : V) := ∑ i : Fin 3,(tokamakLaplacian (fun z => U z i) x)^2
def physicalFirst (U : Field) (x : V) := ∑ i : Fin 3,((U x i)^2+spatial (fun z => U z i) x)

theorem energy_eq {s : ℝ} {g : ℝ×ℝ→ℝ} {c : Angle} (h : ∀ t,g (s,t)=c t) :
    energy 1 g s=angleIntegral (angleSquare c) := intervalIntegral.integral_congr (fun t _ => by
      change g (s,t)^2=c t*c t
      rw [h,pow_two])

/-- Before cutting off, the genuine physical Laplacian costs only one physical
Cartesian derivative and the recovered angular velocity. Constants precede both labels. -/
theorem actual_elliptic_circles {Ω : Set V} {B u : Field} {p ψ : Scalar} {y : V} {J : Set ℝ} {r : ℝ}
    {H : ℝ→ℝ} {F : QSR.TokamakTaylor.Cyl→V} {ch : ActualChart Ω B u p ψ y J r H F} {a o : V}
    (f : PhysicalFamily ch a o) (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {h : ℝ} (_hp : 0<h) (band : h<f.b/2) :
    ∃ k≥0, ∀ l∈Icc (totalPressure p B y-h) (totalPressure p B y+h), ∀ s∈Icc (ψ y-h) (ψ y+h),
      let pos := physicalPoint F H (ψ y) (totalPressure p B y) l s
      let U := corrected (K a o) B p
      (∫ t in (0:ℝ)..1, lapMass U (pos t)) ≤ k*
        (∫ t in (0:ℝ)..1, physicalFirst U (pos t)+((f.data l).vel zero_lt_one (s,t))^2) := by
  let E := periodicPosition F H
  let r₀ := ψ y
  let l₀ := totalPressure p B y
  let U := corrected (K a o) B p
  let δ := act (K a o) ψ
  have br : h<r := band.trans_le ((half_lt_self f.bp).le.trans f.br)
  obtain ⟨C,cp,ell⟩ := compact_field_laplacian ch dom eq qs br
  obtain ⟨N,jp,jets⟩ := local_square_jets ch dom eq qs br
  have inc (z : ℝ) : Icc (z-h) (z+h)⊆around z (f.b/2) := fun _ m => ⟨by linarith [m.1],by linarith [m.2]⟩
  obtain ⟨_,_,_,_,L,lp,recov⟩ := f.compact_physical_estimates dom eq qs isCompact_Icc (inc l₀) (inc r₀)
  refine ⟨3*C*(1+N^2*L),by positivity,?_⟩
  intro l hl s hs pos U'
  let w : Plane := (s-r₀,l-l₀)
  have wc : w∈closedBall (0:Plane) h := by
    rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
    dsimp only [w,r₀,l₀]
    exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,⟨by linarith [hl.1],by linarith [hl.2]⟩⟩
  have mem := closedBall_subset_ball br wc
  have data t := ch.periodic_fields dom eq qs (q:=(t,w)) mem
  have e (t : ℝ) : ContDiffAt ℝ ∞ E (t,w) := (data t).2.1
  have reg (t : ℝ) := smooth_original eq qs a o (data t).1
  let D := mkTrace w δ (fun t => (reg t).1) e
  let Z := fun i => mkTrace w (fun x => U x i) (fun t => (reg t).2 i) e
  let d₀ := f.data l
  let W := f.cartesianU dom eq qs l
  let vel : Angle := ⟨fun t => (d₀.vel zero_lt_one) (s,t),(d₀.vel zero_lt_one).smooth.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  have st : (l,s)∈around l₀ (f.b/2) ×ˢ around r₀ (f.b/2) := ⟨inc _ hl,inc _ hs⟩
  have ids (t : ℝ) := f.cartesian_trace_germs dom eq qs (v:=(l,s,t)) st
  have dtr (t : ℝ) := sampled_columns (k:=fun b => (f.data b).delta) (G:=δ ∘ E)
    ((reg t).1.differentiableAt (by simp) |>.comp (place r₀ l₀ l s t) ((e t).differentiableAt (by simp))) (ids t).1
  have utr (i : Fin 3) (t : ℝ) := sampled_columns (k:=fun b => f.cartesianU dom eq qs b i) (G:=(fun x => U x i) ∘ E)
    (((reg t).2 i).differentiableAt (by simp) |>.comp (place r₀ l₀ l s t) ((e t).differentiableAt (by simp))) ((ids t).2 i)
  let pressureDer := fun q : ℝ×ℝ => deriv (fun h => δ (pressureSlice F H r₀ (h-l₀) q)) l
  have change : angleIntegral (angleSquare D.val)+angleIntegral (angleSquare D.dr)+angleIntegral (angleSquare D.dt)+angleIntegral (angleSquare D.dl)≤
      L*(angleIntegral (angleSquare vel)+(∑ i,(angleIntegral (angleSquare (Z i).val)+angleIntegral (angleSquare (Z i).dr)))+
        ∑ i,angleIntegral (angleSquare (Z i).dt)) := by
    have z := (recov l hl s hs).2.2
    change energy 1 d₀.delta.val s+energy 1 d₀.delta.dr.val s+energy 1 d₀.delta.dt.val s+energy 1 pressureDer s≤
      L*(energy 1 (d₀.vel zero_lt_one).val s+∑ i,(energy 1 (W i).val s+energy 1 (dr (W i).val) s)+∑ i,energy 1 (W i).dt.val s) at z
    have ev (i : Fin 3) : energy 1 (W i).val s=angleIntegral (angleSquare (Z i).val) := energy_eq (fun t => (utr i t).1)
    have er (i : Fin 3) : energy 1 (dr (W i).val) s=angleIntegral (angleSquare (Z i).dr) := energy_eq (fun t => (utr i t).2.2.2.1)
    have et (i : Fin 3) : energy 1 (W i).dt.val s=angleIntegral (angleSquare (Z i).dt) := energy_eq (fun t => (utr i t).2.1)
    rw [energy_eq (c:=D.val) (fun t => (dtr t).1),energy_eq (c:=D.dr) (fun t => (dtr t).2.2.1),
      energy_eq (c:=D.dt) (fun t => (dtr t).2.1),energy_eq (c:=D.dl) (fun t => (dtr t).2.2.2.2),
      energy_eq (c:=vel) (fun _ => rfl)] at z
    simpa only [ev,er,et] using z
  have point (t : ℝ) (ht : t∈Icc 0 1) (i : Fin 3) :
      ((Z i).lap t)^2≤C*((∑ j,(Z j).first t)+D.first t) := by
    have b := ell (t,w) ⟨ht,wc⟩ a o i
    change _≤C*((∑ j,((U (E (t,w)) j)^2+spatial (fun z => U z j) (E (t,w))))+δ (E (t,w))^2+spatial δ (E (t,w))) at b
    let x := E (t,w)
    change _≤C*((∑ j,(U x j*U x j+spatial (fun z => U z j) x))+(δ x*δ x+spatial δ x))
    simpa only [pow_two,add_assoc] using b
  have squarebound (t : ℝ) (ht : t∈Icc 0 1) : D.physGrad t≤N*((D.dt t)^2+(D.dr t)^2+(D.dl t)^2) ∧
      ∀ i, ((Z i).dr t)^2+((Z i).dt t)^2≤N*(Z i).physGrad t := by
    have q := jets (t,w) ⟨ht,wc⟩
    refine ⟨(q δ ((reg t).1.differentiableAt (by simp))).2,fun i => ?_⟩
    have all := (q (fun x => U x i) (((reg t).2 i).differentiableAt (by simp))).1
    change ((Z i).dt t)^2+((Z i).dr t)^2+((Z i).dl t)^2≤N*(Z i).physGrad t at all
    linarith only [all,sq_nonneg ((Z i).dl t)]
  have est := compare_integrated cp.le jp lp (fun i t => spatial_nonneg _ _) point squarebound change
  have left : (∫ t in (0:ℝ)..1,lapMass U' (pos t))=∑ i,angleIntegral (angleSquare (Z i).lap) := by
    rw [←angleIntegral_sum]
    apply intervalIntegral.integral_congr
    intro t _
    rw [angle_apply_sum]
    exact Finset.sum_congr rfl (fun i _ => pow_two _)
  have right : (∫ t in (0:ℝ)..1,physicalFirst U' (pos t)+((f.data l).vel zero_lt_one (s,t))^2)=
      angleIntegral (∑ i,(Z i).first)+angleIntegral (angleSquare vel) := by
    rw [←angleIntegral_add]
    apply intervalIntegral.integral_congr
    intro t _
    rw [ContinuousMap.add_apply,angle_apply_sum]
    refine congrArg₂ (·+·) (Finset.sum_congr rfl (fun i _ => ?_)) (pow_two _)
    change _=U (E (t,w)) i*U (E (t,w)) i+spatial _ _
    rw [pow_two]
    rfl
  rw [left,right]
  exact est

#print axioms actual_elliptic_circles
end QSR.FrontResidual
