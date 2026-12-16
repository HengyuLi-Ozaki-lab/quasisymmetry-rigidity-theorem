import QSR.Release2.a3_product.poisson
import QSR.Release2.front_coupling.common_phase

noncomputable section
namespace QSR.ProductPhase
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth Set Metric Filter
open scoped Topology
open private hessSize form_upper compact_upper from QSR.Release2.front_coupling.common_phase

/-- A lower bound on lambda may be prescribed before the actual weighted
Laplacian estimate is constructed. -/
theorem laplace_above (S : Smooth) {y : V} (level : S y=0) (reg : 0<normSq (normal S y)) (L : ℝ) :
    ∃ lam≥L,0<lam ∧ ∃ (O : Set V) (C T : ℝ), IsOpen O ∧ y∈O ∧ 0<C ∧ 1≤T ∧
      ∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ τ≥T,let φ:=expScale (-lam) S
        τ^3*weighted τ φ (square f)+τ*weighted τ φ (gradSq f)+τ⁻¹*weighted τ φ (hessSq f)≤
          C*weighted τ φ (square (lap f)) := by
  have compact := isCompact_closedBall y 1
  have shapeCont : Continuous (hessSize S) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (D i (D j S)).regular.continuous.abs
  obtain ⟨H,hn,shape⟩ := compact_upper compact shapeCont
  have sy : 0<gradSq S y := by simpa [gradSq,gradProd,normSq,normal,total_val,mul_val,pow_two] using reg
  let d := gradSq S y/2
  have dp : 0<d := half_pos sy
  let lam := max L ((8*H+4)/d+1)
  have big : (8*H+4)/d+1≤lam := le_max_right .. 
  have l1 : 1≤lam := by linarith [show 0≤(8*H+4)/d by positivity]
  have lp : 0<lam := zero_lt_one.trans_le l1
  have mid : 8*H+4≤lam*d := (div_le_iff₀ dp).mp (by linarith)
  have strong : 8*lam*H+4≤lam^2*d := by nlinarith only [mul_le_mul_of_nonneg_left mid lp.le,l1]
  let φ := expScale (-lam) S
  let O := ball y 1 ∩ {x | d<gradSq S x} ∩ {x | 1/2<φ x} ∩ {x | φ x<2}
  have op : IsOpen O := ((isOpen_ball.inter (isOpen_lt continuous_const (gradSq S).regular.continuous)).inter
    (isOpen_lt continuous_const φ.regular.continuous)).inter (isOpen_lt φ.regular.continuous continuous_const)
  have val : φ y=1 := by change Real.exp (-lam*S y)=1; simp [level]
  have inside : y∈O := ⟨⟨⟨mem_ball_self zero_lt_one,half_lt_self sy⟩,by change 1/2<φ y; rw [val]; norm_num⟩,
    by change φ y<2;rw [val];norm_num⟩
  obtain ⟨K,kn,b4⟩ := compact_upper compact (lap (lap φ)).regular.continuous
  obtain ⟨G,gn,b1⟩ := compact_upper compact (gradSq φ).regular.continuous
  obtain ⟨J,jn,b2⟩ := compact_upper compact (hessSq φ).regular.continuous
  let c := lam^2*d/4
  let M := 2*lam*H
  let T := max 1 ((8*(M+1)^2+K)/c)
  let a := (3*c)⁻¹
  let b := 4+2*G^2/(3*c)
  let C := a+(1/2+2*G*a)+5*(b+G/2+(J+G^2)*a)
  have cp : 0<c := by dsimp [c]; positivity
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have pos : 0<C := by dsimp [C]; positivity
  have inball {x : V} (h : x∈O) : x∈closedBall y 1 := ball_subset_closedBall h.1.1.1
  have bounds : PhaseBounds φ O c M K :=
    bounds_of_convexification S lp hn strong (fun _ h => h.1.1.2.le)
      (fun x h v => (form_upper S x v).trans (mul_le_mul_of_nonneg_right (shape x (inball h)) (normSq_pos v)))
      (fun _ h => ⟨h.1.2.le,h.2.le⟩) (fun x h => b4 x (inball h))
  refine ⟨lam,le_max_left ..,lp,O,C,T,op,inside,pos,le_max_left ..,?_⟩
  intro f cf supp τ ltau
  have sc : 8*(M+1)^2+K≤c*τ := by
    simpa only [mul_comm τ c] using (div_le_iff₀ cp).mp ((le_max_right _ _).trans ltau)
  exact physical_weighted_laplacian φ f cf ((le_max_left _ _).trans ltau) cp kn gn jn sc
    ⟨fun x hx => bounds.gradient x (supp hx),fun x hx => bounds.lower x (supp hx),
      fun x hx => bounds.normal x (supp hx),fun x hx => bounds.fourth x (supp hx)⟩
    (fun x hx => b1 x (inball (supp hx))) (fun x hx => b2 x (inball (supp hx)))

/-- One open set and precisely one exponential phase support the genuine
Laplacian test-function estimate and the genuine variable principal bracket. -/
theorem shared_estimate_and_poisson (d : Smooth) (e g : Components) (S : Smooth) {y : V}
    (small : rankSize d e g y<1) (reg : 0<normSq (normal S y)) (level : S y=0) :
    ∃ (lam : ℝ) (O : Set V) (C T : ℝ),0<lam ∧ IsOpen O ∧ y∈O ∧ 0<C ∧ 1≤T ∧
      let φ := expScale (-lam) S
      (∀ f : Smooth,CS f → tsupport f.value⊆O → ∀ τ≥T,
        τ^3*weighted τ φ (square f)+τ*weighted τ φ (gradSq f)+τ⁻¹*weighted τ φ (hessSq f)≤
          C*weighted τ φ (square (lap f))) ∧
      ∀ x∈O,∀ t : Smooth,(t=cn 0∨t=d) → ∀ τ>0,∀ ξ : V,
        let A := rankMatrix t e g
        realPart A φ τ ξ x=0 → 4*τ^3*(lam*φ x)^3≤poisson A φ τ x ξ := by
  obtain ⟨L,_,bounds⟩ := common_physical_poisson d e g S small reg
  obtain ⟨lam,hL,lp,O,C,T,op,inside,cp,tp,est⟩ := laplace_above S level reg L
  obtain ⟨O',box,op',mem⟩ := _root_.mem_nhds_iff.mp bounds
  exact ⟨lam,O∩O',C,T,lp,op.inter op',⟨inside,mem⟩,cp,tp,
    fun f cf supp => est f cf (supp.trans inter_subset_left),
    fun _ h => box h.2 lam hL⟩

#print axioms laplace_above
#print axioms shared_estimate_and_poisson
end QSR.ProductPhase
