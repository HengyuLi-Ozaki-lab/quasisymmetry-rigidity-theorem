import QSR.Release2.a3_product.spatial_gap
import QSR.Release2.ma.t2_interface_ball

/-! A fixed reference-space phase for all sufficiently small dilations of a
physical regular interface. The curvature error is paid for by the strictly
positive Euclidean quadratic penalty on the unknown side. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.Target QSR.RotationVariation QSR.ProductPhase QSR.FrontCarleman QSR.FrontCarleman.Smooth
open Metric Matrix Set Filter
open scoped Topology ContDiff
open private length_sq from QSR.TokamakRadialPhase

private def coord (i : Fin 3) : Smooth :=
  ⟨fun x => x i,(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i).contDiff⟩

private theorem Dcoord (i j : Fin 3) (x : V) : D j (coord i) x=if i=j then 1 else 0 := by
  change fderiv ℝ ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i) : V→ℝ) x (basisVec j)=_
  rw [ContinuousLinearMap.fderiv]
  simp [basisVec,Pi.single_apply,eq_comm]

def tangentTag (n : V) (σ ε : ℝ) : Smooth :=
  cn σ*(total fun i => coord i*cn (n i))+cn ε*radialPenalty 0

theorem tangentTag_value (n z : V) (σ ε : ℝ) :
    tangentTag n σ ε z=σ*(z ⬝ᵥ n)+ε*normSq z := by
  simp [tangentTag,add_val,mul_val,cn_val,total_val,coord,radialPenalty_value,dotProduct]

theorem tangentTag_center (n : V) (σ ε : ℝ) :
    tangentTag n σ ε 0=0 ∧ normal (tangentTag n σ ε) 0=σ • n := by
  constructor
  · simp [tangentTag_value,normSq]
  · funext i
    have r : D i (radialPenalty 0) 0=0 := congrFun (radialPenalty_center 0).2 i
    fin_cases i <;> simp [normal,tangentTag,D_mul,D_add,D_cn,Dcoord,r,total,Pi.smul_apply,cn_val] <;> exact Or.inr r

/-- The radius applies uniformly to every reference point in the unit ball on
the actual curved unknown side. Both choices of the outward flux sign work. -/
theorem curved_unknown_side {ψ : Scalar} {y : V} (smooth : ContDiffAt ℝ ∞ ψ y)
    {σ ε : ℝ} (sign : σ=1 ∨ σ= -1) (ep : 0<ε) :
    ∃ (r : ℝ),0<r ∧ ∀ (ρ : ℝ),0<ρ → ρ<r → ∀ z : V, ‖z‖≤1 →
      0≤σ*(ψ (y+ρ•z)-ψ y) →
      ε/2*normSq z≤tangentTag (grad ψ y) σ ε z := by
  obtain ⟨M,mp,near⟩ := QSR.TokamakInterfaceBall.flux_taylor_bound smooth
  obtain ⟨b,bp,sub⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨min b (ε/(2*M)),lt_min bp (by positivity),?_⟩
  intro ρ rp small z ball side
  have delta : y+ρ•z-y=ρ•z := by abel
  have inside : y+ρ•z∈Metric.ball y b := by
    rw [Metric.mem_ball,dist_eq_norm,delta,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
    exact (mul_le_of_le_one_right rp.le ball).trans_lt (small.trans_le (min_le_left ..))
  have rem := sub inside
  change |ψ (y+ρ•z)-ψ y-(y+ρ•z-y) ⬝ᵥ grad ψ y|≤M*cartLength (y+ρ•z-y)^2 at rem
  rw [delta,length_sq,smul_dotProduct,smul_dotProduct,dotProduct_smul] at rem
  simp only [smul_eq_mul] at rem
  have ns : z ⬝ᵥ z=normSq z := by simp [dotProduct,normSq,pow_two]
  rw [ns] at rem
  have signed : -(σ*(ρ*(z ⬝ᵥ grad ψ y)))≤M*(ρ*(ρ*normSq z)) := by
    rcases sign with rfl|rfl <;> simp only [one_mul,neg_one_mul,neg_neg] at * <;>
      linarith [(abs_le.mp rem).1,(abs_le.mp rem).2]
  have divided : -(σ*(z ⬝ᵥ grad ψ y))≤M*ρ*normSq z := by
    apply le_of_mul_le_mul_left _ rp
    linarith only [signed]
  have msmall := (lt_div_iff₀ (show 0<2*M by positivity)).mp (small.trans_le (min_le_right ..))
  rw [tangentTag_value]
  nlinarith only [divided,mul_le_mul_of_nonneg_right msmall.le (normSq_pos z)]

theorem tangent_annulus_gap {ψ : Scalar} {y : V} (smooth : ContDiffAt ℝ ∞ ψ y)
    {σ ε lam a : ℝ} (sign : σ=1 ∨ σ= -1) (ep : 0<ε) (lp : 0<lam) (ap : 0<a) :
    ∃ (r : ℝ),0<r ∧  Real.exp (-lam*(ε/2)*a^2)<1 ∧ ∀ (ρ : ℝ),0<ρ → ρ<r → ∀ z : V,‖z‖≤1 →
      0≤σ*(ψ (y+ρ•z)-ψ y) → a^2≤normSq z →
      expScale (-lam) (tangentTag (grad ψ y) σ ε) z≤Real.exp (-lam*(ε/2)*a^2) := by
  obtain ⟨r,rp,lower⟩ := curved_unknown_side smooth sign ep
  refine ⟨r,rp,Real.exp_lt_one_iff.mpr (by have := mul_pos (mul_pos lp (half_pos ep)) (sq_pos_of_pos ap);linarith),?_⟩
  intro ρ hp small z inside side outside
  have low := (mul_le_mul_of_nonneg_left outside (half_pos ep).le).trans (lower ρ hp small z inside side)
  change Real.exp _≤_
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left low lp.le]

#print axioms tangentTag_center
#print axioms curved_unknown_side
#print axioms tangent_annulus_gap
end QSR.Divergence
