import QSR.Release2.front_residuals.transport_tags
import QSR.Release2.front_coordinates.physical_crossing

/-! Physical and chart densities at fixed total pressure, traced in the same measure. -/
noncomputable section
namespace QSR.FrontResidual
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.FrontVolume
open QSR.ProjectedTransport QSR.FrontGreen QSR.CircleEnergy Set MeasureTheory
open scoped ContDiff Interval Topology

def jetSquares (U : Fin 3→Loop 1) (z : ℝ×ℝ) :=
  ∑ i, ((U i z)^2+(dr (U i).val z)^2+(dr (dr (U i).val) z)^2)
def sourceSquares (U : Fin 3→Loop 1) (v : Cyl) (χ : ℝ→ℝ) (z : ℝ×ℝ) :=
  χ z.1^2*(v z^2+jetSquares U z)+(deriv χ z.1)^2*v z^2

theorem jetSquares_cont (U : Fin 3→Loop 1) : Continuous (jetSquares U) :=
  continuous_finset_sum _ fun i _ => (((U i).smooth.continuous.pow 2).add
    ((dr_smooth (U i).smooth).continuous.pow 2)).add ((dr_smooth (dr_smooth (U i).smooth)).continuous.pow 2)

theorem circle_jetSquares (U : Fin 3→Loop 1) (s : ℝ) :
    (∫ t in (0:ℝ)..1,jetSquares U (s,t))=secondEnergy 1 (fun i => (U i).val) s := by
  have c (i : Fin 3) : Continuous (fun t : ℝ => U i (s,t)) := (U i).smooth.continuous.comp (continuous_const (y:=s) |>.prodMk continuous_id)
  have d (i : Fin 3) : Continuous (fun t : ℝ => dr (U i).val (s,t)) := (dr_smooth (U i).smooth).continuous.comp (continuous_const (y:=s) |>.prodMk continuous_id)
  have e (i : Fin 3) : Continuous (fun t : ℝ => dr (dr (U i).val) (s,t)) := (dr_smooth (dr_smooth (U i).smooth)).continuous.comp (continuous_const (y:=s) |>.prodMk continuous_id)
  have row (i : Fin 3) : IntervalIntegrable (fun t => (U i (s,t))^2+(dr (U i).val (s,t))^2+
      (dr (dr (U i).val) (s,t))^2) volume 0 1 :=
    ((((c i).pow 2).add ((d i).pow 2)).add ((e i).pow 2)).intervalIntegrable 0 1
  rw [secondEnergy,firstEnergy,←Finset.sum_add_distrib]
  simp only [jetSquares]
  rw [intervalIntegral.integral_finset_sum (fun i _ => row i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_add ((((c i).pow 2).add ((d i).pow 2)).intervalIntegrable ..) (((e i).pow 2).intervalIntegrable ..),
    intervalIntegral.integral_add (((c i).pow 2).intervalIntegrable ..) (((d i).pow 2).intervalIntegrable ..)]
  rfl

theorem circle_sourceSquares (U : Fin 3→Loop 1) (v : Loop 1) (χ : ℝ→ℝ) (s : ℝ) :
    (∫ t in (0:ℝ)..1,sourceSquares U v.val χ (s,t))=
      χ s^2*(energy 1 v.val s+secondEnergy 1 (fun i => (U i).val) s)+deriv χ s^2*energy 1 v.val s := by
  have cv : Continuous (fun t : ℝ => v (s,t)^2) := (v.smooth.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
  have cj : Continuous (fun t : ℝ => jetSquares U (s,t)) := (jetSquares_cont U).comp (continuous_const.prodMk continuous_id)
  simp only [sourceSquares]
  rw [intervalIntegral.integral_add ((continuous_const (y:=χ s^2) |>.mul (cv.add cj)).intervalIntegrable ..)
    ((continuous_const (y:=deriv χ s^2) |>.mul cv).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (cv.intervalIntegrable ..) (cj.intervalIntegrable ..),circle_jetSquares]
  rfl

def boxPoint (D : PhysicalBox) (l r t : ℝ) := D.X (unpack.symm (l,r,t))

theorem param_cont (D : PhysicalBox) (l : ℝ) : Continuous (fun z : ℝ×ℝ => boxPoint D l z.1 z.2) := by
  have id (q : ℝ×ℝ) : unpack.symm (l,q)=![l,q.1,q.2] := by
    ext i;fin_cases i <;> rfl
  simp only [boxPoint,id]
  apply D.continuous.comp
  apply continuous_pi
  intro i;fin_cases i <;> simp <;> fun_prop

theorem actual_slice (D : PhysicalBox) {h : ℝ} (hp : 0≤h) (per : D.period=1)
    (r₀ : D.r₀= -h) (r₁ : D.r₁=h) (g : Smooth) (l : ℝ) :
    D.slice g l=∫ s in -h..h, ∫ t in (0:ℝ)..1,g (boxPoint D l s t) := by
  rw [PhysicalBox.slice, per,r₀,r₁,intervalIntegral.integral_of_le (by linarith : -h≤h),integral_Icc_eq_integral_Ioc]
  rfl

def physicalMass (g : Fin 3→Smooth) (v e : Smooth) :=
  total (fun i => square (g i))+total (fun i => gradSq (g i))+square v+
    total (fun i => hessSq (g i))+square e

theorem mass_nonneg (g : Fin 3→Smooth) (v e : Smooth) (x : V) : 0≤physicalMass g v e x := by
  simp only [physicalMass,add_val,total_val,gradSq,gradProd,hessSq,square,mul_val]
  simp only [Fin.sum_univ_three,←sq]
  positivity

theorem density_value (τ : ℝ) (P g : Smooth) (x : V) :
    density τ P g x=Real.exp (2*τ*P x)*g x := by
  change Real.exp (τ*P x)*Real.exp (τ*P x)*g x=_
  rw [←Real.exp_add];ring_nf

theorem source_density (τ : ℝ) (P : Smooth) (g : Fin 3→Smooth) (v e : Smooth) (x : V) :
    (lowerDensity τ P g v+layerDensity τ P g hessSq+density τ P (square e)) x=
    Real.exp (2*τ*P x)*physicalMass g v e x := by
  simp only [add_val,lowerDensity,layerDensity,total_val,physicalMass,density_value,mul_add,Finset.mul_sum]

#print axioms circle_sourceSquares
#print axioms actual_slice
#print axioms source_density
end QSR.FrontResidual
