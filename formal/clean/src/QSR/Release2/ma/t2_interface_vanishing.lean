import QSR.Release2.ma.t2_interface_absorption
import QSR.Release2.ma.t2_interface_gap

/-! Extract the common zero germ of three elliptic and four transport
quantities from actual differential inequalities with a lower-phase remainder. -/
noncomputable section
namespace QSR.TokamakInterfaceWeight
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.RotationVariation
open T1SecondOrderNorms MeasureTheory Filter Set Finset
open scoped Topology ContDiff
open private length_cont from QSR.TokamakRadialPhase
open private weighted_family smooth_weighted_integrable coordinate_pos from QSR.Release2.ma.t2_interface_absorption

private theorem compare_component {ι : Type*} [Fintype ι] {o : V} {R τ : ℝ}
    {f : ι → Scalar} (rp : 0<R) (sf : ∀ i,ContDiff ℝ ∞ (f i)) (cf : ∀ i,HasCompactSupport (f i))
    (af : ∀ i,tsupport (f i)⊆annulus o R) (i : ι) :
    (∫ x, (Real.exp (τ*interfacePhase o R x)*f i x)^2) ≤ weighted o R τ (squares f) := by
  have integr (j : ι) : integrableWeight o R τ (fun x => (f j x)^2) :=
    smooth_weighted_integrable rp (cf j) (af j) (fun x _ => ((sf j).continuous.continuousAt).pow 2)
      (fun x hx => by simp [(not_mem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds])
  unfold squares
  rw [weighted_family integr]
  simp only [mul_pow]
  exact single_le_sum (f:=fun j => weighted o R τ (fun x => (f j x)^2))
    (fun j _ => integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)

private theorem remainder_bound {o : V} {R τ b : ℝ} {e : Scalar}
    (hτ : 0≤τ) (ce : Continuous e) (ec : HasCompactSupport e) (en : ∀ x,0≤e x)
    (low : ∀ x,e x≠0 → interfacePhase o R x≤b) :
    weighted o R τ e ≤ Real.exp (2*τ*b)*(∫ x,e x) := by
  have ie := ce.integrable_of_hasCompactSupport ec (μ:=volume)
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (en x)) (ie.const_mul _)
  filter_upwards with x
  by_cases h : e x=0
  · simp [h]
  apply mul_le_mul_of_nonneg_right _ (en x)
  rw [sq,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have mult := mul_le_mul_of_nonneg_left (low x h) hτ
  linarith only [mult]

/-- No higher-phase point can carry one of the seven unknowns once the
transition error is zero there. Only compact scalar tests enter. -/
theorem high_phase_zero_germ {o z : V} {R k H b : ℝ} {Z : Field} {f : Fin 3 → Scalar}
    {v : Option (Fin 3) → Scalar} {e : Scalar} (rp : 0<R) (kp : 0<k) (hp : 1≤H)
    (near : z∈annulus o R) (gap : b < interfacePhase o R z)
    (sf : ∀ i,ContDiff ℝ ∞ (f i)) (cf : ∀ i,HasCompactSupport (f i)) (af : ∀ i,tsupport (f i)⊆annulus o R)
    (sv : ∀ i,ContDiff ℝ ∞ (v i)) (cv : ∀ i,HasCompactSupport (v i)) (av : ∀ i,tsupport (v i)⊆annulus o R)
    (cz : ∀ i,∀ x∈tsupport (v i), ContinuousAt Z x)
    (ce : Continuous e) (ec : HasCompactSupport e) (ae : tsupport e⊆annulus o R) (en : ∀ x,0≤e x)
    (low : ∀ x,e x≠0 → interfacePhase o R x≤b)
    (est : ∀ᶠ N : ℕ in atTop, Bounds o R ((N:ℝ)+1/4) k Z f v)
    (lap : ∀ x,squares (fun i => tokamakLaplacian (f i)) x≤H*lower f v x+e x)
    (tr : ∀ x,squares (fun i => act Z (v i)) x≤H*upper f v x+e x) :
    ∀ᶠ x in 𝓝 z, (∀ i, f i x=0) ∧ (∀ j, v j x=0) := by
  let A := max 1 (max (3*(32*5600^2)*H) (H/k^2))
  have ap : 1≤A := le_max_left _ _
  have ae' : 3*(32*5600^2)*H≤A := (le_max_left _ _).trans (le_max_right _ _)
  have at' : H≤k^2*A := by
    rw [mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos kp)).mp ((le_max_right _ _).trans (le_max_right _ _))
  let φ := interfacePhase o R
  have ph (x : V) (hx : x∈annulus o R) : ContinuousAt φ x :=
    (radial_phase_smooth 1 (1/(8*R)) o x ((by linarith : 0<R/4).trans hx.1)).continuousAt
  obtain ⟨M,hm⟩ := exists_nat_gt (16*A^2)
  let C := 4*A*(∫ x,e x)
  have estimates : ∀ᶠ N : ℕ in atTop, let τ := (N:ℝ)+1/4
      (∀ i,(∫ x, (Real.exp (τ*φ x)*f i x)^2) ≤ C*Real.exp (2*τ*b)) ∧
      (∀ i,(∫ x, (Real.exp (τ*φ x)*v i x)^2) ≤ C*Real.exp (2*τ*b)) := by
    filter_upwards [est,eventually_ge_atTop M] with N bounds hN
    intro τ
    have num : (M:ℝ)≤N := by exact_mod_cast hN
    have large : 16*A^2≤τ := by dsimp only [τ]; linarith only [hm,num]
    have tauOne : 1≤τ := by nlinarith only [large,ap,sq_nonneg (A-1)]
    have tp : 0<τ := zero_lt_one.trans_le tauOne
    have ee : integrableWeight o R τ e := smooth_weighted_integrable rp ec ae (fun x _ => ce.continuousAt)
      (fun x h => (not_mem_tsupport_iff_eventuallyEq.mp h).self_of_nhds)
    have bound := coupled_energy rp kp hp ap ae' at' large sf cf af sv cv av cz ee en bounds lap tr
    let w := weighted o R τ
    have lp (j : Fin 3) : 0≤w (layers f j) := integral_nonneg fun x => mul_nonneg (sq_nonneg _)
      (sum_nonneg fun i _ => coordinate_pos (sf i) j x)
    have tv : 0≤w (squares v) := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    have e0 := mul_le_mul_of_nonneg_right (one_le_pow₀ tauOne (n:=3)) (lp 0)
    have e1 := mul_nonneg tp.le (lp 1)
    have e2 := mul_nonneg (inv_nonneg.mpr tp.le) (lp 2)
    have a4 : 1≤4*A := by linarith only [ap]
    have trm := mul_le_mul_of_nonneg_right a4 tv
    change τ^3*w (layers f 0)+τ*w (layers f 1)+τ⁻¹*w (layers f 2)+4*A*w (squares v)≤4*A*w e at bound
    have right : 4*A*w e≤C*Real.exp (2*τ*b) := calc
      _ ≤ 4*A*(Real.exp (2*τ*b)*(∫ x,e x)) :=
        mul_le_mul_of_nonneg_left (remainder_bound tp.le ce ec en low) (by linarith only [a4])
      _ = _ := by dsimp only [C]; ring
    have base : w (layers f 0) ≤ τ^3*w (layers f 0) := by simpa only [one_mul] using e0
    have rb : w (squares v) ≤ 4*A*w (squares v) := by simpa only [one_mul] using trm
    have pos0 := (lp 0).trans base
    have posv := tv.trans rb
    constructor
    · intro i
      have one := compare_component (τ:=τ) rp sf cf af i
      change _ ≤ w (layers f 0) at one
      apply one.trans (le_trans _ right)
      exact base.trans ((le_add_of_nonneg_right e1).trans
        ((le_add_of_nonneg_right e2).trans ((le_add_of_nonneg_right posv).trans bound)))
    · intro i
      apply (compare_component (τ:=τ) rp sv cv av i).trans (le_trans _ right)
      exact rb.trans ((le_add_of_nonneg_left (add_nonneg (add_nonneg pos0 e1) e2)).trans bound)
  have phaseNear : ∀ᶠ x in 𝓝 z, x∈annulus o R := by
    exact ((isOpen_lt continuous_const (length_cont o)).inter
      (isOpen_lt (length_cont o) continuous_const)).mem_nhds near
  filter_upwards [phaseNear,(ph z near).eventually (Ioi_mem_nhds gap)] with x hx above
  constructor
  · intro i
    exact QSR.TokamakInterfaceGap.compact_quarter_sequence_zero (sf i).continuous (cf i) (fun y hy => ph y (af i hy))
      (estimates.mono fun N h => h.1 i) x (ph x hx) above
  · intro i
    exact QSR.TokamakInterfaceGap.compact_quarter_sequence_zero (sv i).continuous (cv i) (fun y hy => ph y (av i hy))
      (estimates.mono fun N h => h.2 i) x (ph x hx) above

#print axioms high_phase_zero_germ
end QSR.TokamakInterfaceWeight
