import QSR.Release2.a3_divergence.tangent_cutoff
import QSR.Release2.a3_divergence.system_energy
import QSR.Release2.a3_divergence.physical_dilation

/-! Common scales and a strict cutoff gap on the actual curved one-sided front. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.Target QSR.ProductPhase QSR.FrontCarleman QSR.FrontCarleman.Smooth Set Metric Filter Matrix
open scoped Topology
open private physical_norm_bounds from QSR.TokamakCutoffDecay
open private length_sq from QSR.TokamakRadialPhase

private theorem euclid_lower (v : V) : ‖v‖^2≤normSq v := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (physical_norm_bounds v).1 2
  rw [length_sq] at h
  simpa only [dotProduct,normSq,pow_two] using h

/-- The radius, reference cutoff, phase and absorption are selected from the
undilated data. The one-sided zero hypothesis concerns the actual flux. -/
theorem front_packet (A : MatrixField) (sym : Symmetric A) (U : VectorField) (ψ : Smooth) (y : V)
    {σ c H : ℝ} (sign : σ=1 ∨ σ= -1) (reg : grad ψ.value y≠0)
    (cp : 0<c) (ell : ∀ ξ : V,c*normSq ξ≤principal A y ξ) (hn : 0≤H)
    (system : ∀ᶠ x in 𝓝 y,pointProduct3 A U x≤H*pointMass3 U x)
    (known : ∀ᶠ x in 𝓝 y,σ*(ψ x-ψ y)<0 → ∀ i,U i x=0) :
    ∃ (ρ a C T k b : ℝ) (φ : Smooth),0<ρ ∧ 0<a ∧ 0<C ∧ 0≤k ∧ C*k<1 ∧ b<φ 0 ∧
      (∀ x∈closedBall (0:V) (2*a),pointProduct3 (rescaleMatrix A y ρ) (rescaleFields U y ρ) x≤
        k*pointMass3 (rescaleFields U y ρ) x) ∧
      (∀ x∈closedBall (0:V) (2*a),b<φ x → x∈ball (0:V) a ∨
        ∀ i,(rescaleFields U y ρ i).value=ᶠ[𝓝 x] 0) ∧
      ∀ f : Smooth,CS f → tsupport f.value⊆closedBall (0:V) (2*a) → ∀ t≥T,
        fourthOrderEnergy t φ f≤C*weighted t φ (square (hessianOperator (rescaleMatrix A y ρ) (lap f))) := by
  let n := grad ψ.value y
  let S := tangentTag n σ 1
  have nn : σ • n≠0 := by rcases sign with rfl|rfl <;> simpa [n] using reg
  have positive : 0<normSq (normal S 0) := by
    rw [(tangentTag_center n σ 1).2]
    exact (sq_pos_of_pos (norm_pos_iff.mpr nn)).trans_le (euclid_lower _)
  obtain ⟨lam,r,C,T,lp,rp,Cp,_,est⟩ := scaled_product A sym y S (tangentTag_center n σ 1).1 positive cp ell
  obtain ⟨r₁,p₁,_,phys⟩ := dilate_system_unit_ball A U y hn system
  obtain ⟨r₂,p₂,early⟩ := Metric.eventually_nhds_iff_ball.mp known
  let a := min r 1/4
  have ap : 0<a := by dsimp only [a]; positivity
  have ar : 2*a<r := by dsimp only [a];linarith [min_le_left r 1,lt_min rp zero_lt_one]
  have au : 2*a<1 := by dsimp only [a];linarith [min_le_right r (1:ℝ)]
  let φ := expScale (-lam) S
  let b := Real.exp (-lam*((1:ℝ)/2)*a^2)
  obtain ⟨r₃,p₃,g,angular⟩ := tangent_annulus_gap (ψ:=ψ.value) (y:=y) ψ.regular.contDiffAt sign zero_lt_one lp ap
  have d : 0<1/(C*H+1) := by positivity
  let cap := min (min r r₁) (min (min r₂ r₃) (min 1 (1/(C*H+1))))
  have capPos : 0<cap := lt_min (lt_min rp p₁) (lt_min (lt_min p₂ p₃) (lt_min zero_lt_one d))
  let ρ := cap/2
  have ρp : 0<ρ := half_pos capPos
  have strict : ρ<cap := half_lt_self capPos
  have first := strict.trans_le (min_le_left ..)
  have second := strict.trans_le (min_le_right ..)
  have h₁ : ρ<r := first.trans_le (min_le_left ..)
  have h₂ : ρ<r₁ := first.trans_le (min_le_right ..)
  have h₃ : ρ<r₂ := (second.trans_le (min_le_left ..)).trans_le (min_le_left ..)
  have h₄ : ρ<r₃ := (second.trans_le (min_le_left ..)).trans_le (min_le_right ..)
  have h₅ : ρ<1 := (second.trans_le (min_le_right ..)).trans_le (min_le_left ..)
  have h₆ : ρ<1/(C*H+1) := (second.trans_le (min_le_right ..)).trans_le (min_le_right ..)
  have absorb : C*(ρ^2*H)<1 := by
    have h := (lt_div_iff₀ (by positivity : 0<C*H+1)).mp h₆
    nlinarith only [h,ρp,mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ρp.le h₅.le) (mul_nonneg Cp.le hn)]
  have center : φ 0=1 := by change Real.exp (-lam*S 0)=1;rw [(tangentTag_center n σ 1).1,mul_zero,Real.exp_zero]
  have sub : closedBall (0:V) (2*a)⊆ball 0 r := closedBall_subset_ball ar
  have unit : closedBall (0:V) (2*a)⊆closedBall 0 1 := closedBall_subset_closedBall au.le
  refine ⟨ρ,a,C,T,ρ^2*H,b,φ,ρp,ap,Cp,mul_nonneg (sq_nonneg _) hn,absorb,center ▸ g,
    fun x hx => phys ρ ⟨ρp.le,h₂.le⟩ x (unit hx),?_,
    fun f fc supp t ht => est ρ (by rwa [abs_of_pos ρp]) f fc (supp.trans sub) t ht⟩
  intro x hx high
  by_cases core : x∈ball (0:V) a
  · exact Or.inl core
  right
  have ax : a≤‖x‖ := le_of_not_gt (by simpa [mem_ball,dist_zero_right] using core)
  have ux : ‖x‖≤1 := by simpa [mem_closedBall,dist_zero_right] using unit hx
  have neg : σ*(ψ (y+ρ•x)-ψ y)<0 := by
    by_contra! pos
    exact (not_le_of_gt high) (angular ρ ρp h₄ x ux pos
      ((pow_le_pow_left₀ ap.le ax 2).trans (euclid_lower x)))
  have mapC : Continuous (fun z : V => y+ρ•z) := continuous_const.add (continuous_const.smul continuous_id)
  have iy : y+ρ•x∈ball y r₂ := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ρp]
    exact (mul_le_of_le_one_right ρp.le ux).trans_lt h₃
  have nb := mapC.continuousAt.eventually (isOpen_ball.mem_nhds iy)
  have side := (continuous_const.mul ((ψ.regular.continuous.comp mapC).sub continuous_const)).continuousAt.eventually_lt continuousAt_const neg
  intro i
  filter_upwards [nb,side] with z iz sz
  exact early _ iz sz i

#print axioms front_packet
end QSR.Divergence
