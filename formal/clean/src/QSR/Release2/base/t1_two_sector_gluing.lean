import QSR.Release2.base.t1_product_assembly

/-! Physical cutoffs and absorption for the low and high curvature sectors.
All three raw layers use the Fréchet norms and weights of SecondOrderEstimate. -/
noncomputable section
namespace T1TwoSectorGluing
open QSR.LocalJet QSR.Target QSR.TokamakScalarCommutator QSR.TokamakRellich T1ProductAssembly
open Set Metric MeasureTheory Filter Finset Matrix
open scoped ContDiff Topology ENNReal
open private derivative_mul partial_add partial_congr smooth_partial from QSR.TokamakScalarCommutator
open private partial_bound from QSR.TokamakInnerCommutator
open private length_shift from QSR.TokamakOuterResidual
open private physical_norm_bounds from QSR.TokamakCutoffDecay
open private second_nonnegative from QSR.Release2.base.t1_product_assembly
open private compact_lp ltwo ltwo_scale from QSR.TokamakCutoffAssembly

def lowPart (x : V) (ρ : ℝ) (f : Scalar) : Scalar := fun y => tokamakRadialCutoff x ρ y * f y
def highPart (x : V) (ρ : ℝ) (f : Scalar) : Scalar := fun y => (1-tokamakRadialCutoff x ρ y) * f y

private theorem split_eq (x : V) (ρ : ℝ) (f : Scalar) : lowPart x ρ f + highPart x ρ f = f := by
  funext y
  simp only [Pi.add_apply,lowPart,highPart]
  ring

private theorem product_support (χ f : Scalar) : tsupport (fun y => χ y*f y) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro y hy
  exact subset_tsupport _ (fun hz => hy (by simp [hz]))

/-- Both physical pieces are admissible on the same ball and obey the closed
sector restrictions, including the endpoints of the transition. -/
theorem sector_tests {x : V} {R ρ : ℝ} (hr : 0<ρ) {f : Scalar} (test : TokamakPuncturedTest x R f) :
    TokamakPuncturedTest x R (lowPart x ρ f) ∧
    tsupport (lowPart x ρ f) ⊆ {y | radius x y ≤ 2*ρ} ∧
    TokamakPuncturedTest x R (highPart x ρ f) ∧
    tsupport (highPart x ρ f) ⊆ {y | ρ ≤ radius x y} := by
  obtain ⟨sc,vals⟩ := tokamak_radial_cutoff_values x hr
  have part {χ : Scalar} (sm : ContDiff ℝ ∞ χ) : TokamakPuncturedTest x R (fun y => χ y*f y) :=
    ⟨sm.mul test.1,HasCompactSupport.of_support_subset_isCompact test.2.1
      ((subset_tsupport _).trans (product_support χ f)),(product_support χ f).trans test.2.2⟩
  refine ⟨part sc,?_,part (contDiff_const.sub sc),?_⟩
  · apply closure_minimal _ (isClosed_le (length_shift x) continuous_const)
    intro y hy
    by_contra! h
    exact hy (by simp [lowPart,(vals y).2.2.2 (le_of_not_ge h)])
  · apply closure_minimal _ (isClosed_le continuous_const (length_shift x))
    intro y hy
    by_contra! h
    exact hy (by simp [highPart,(vals y).2.2.1 (le_of_not_ge h)])

private theorem d1 {f : Scalar} (sf : ContDiff ℝ ∞ f) (y : V) (i : Fin 3) :
    |cartesianPartial i f y| ≤ ‖iteratedFDeriv ℝ 1 f y‖ := by
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using partial_bound (sf.contDiffAt (x := y)) i 0

private theorem d2 {f : Scalar} (sf : ContDiff ℝ ∞ f) (y : V) (i j : Fin 3) :
    |derivative (.second i j) f y| ≤ ‖iteratedFDeriv ℝ 2 f y‖ := by
  have sj : ContDiff ℝ ∞ (cartesianPartial j f) := (sf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (d1 sj y i).trans (partial_bound sf.contDiffAt j 1)

def cutoffCommutator (P : Coefficients) (χ f : Scalar) : Scalar :=
  fun y => ∑ i, ∑ j, P (.second i j) y * coefficientTerms (.second i j) χ f y

theorem principal_cutoff (P : Coefficients) {χ f : Scalar}
    (sc : ContDiff ℝ ∞ χ) (sf : ContDiff ℝ ∞ f) (y : V) :
    tokamakPrincipalAction P (fun z => χ z*f z) y =
      χ y*tokamakPrincipalAction P f y + cutoffCommutator P χ f y := by
  simp only [tokamakPrincipalAction,cutoffCommutator,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [derivative_mul isOpen_univ sc.contDiffOn sf.contDiffOn (.second i j) (mem_univ y)]
  ring

private theorem principal_add (P : Coefficients) {f g : Scalar}
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (y : V) :
    tokamakPrincipalAction P (f+g) y = tokamakPrincipalAction P f y + tokamakPrincipalAction P g y := by
  simp only [tokamakPrincipalAction,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← mul_add]
  apply congrArg (_ * ·)
  exact (partial_congr isOpen_univ (partial_add isOpen_univ sf.contDiffOn sg.contDiffOn j) i (mem_univ y)).trans
    (partial_add isOpen_univ (smooth_partial isOpen_univ sf.contDiffOn j)
       (smooth_partial isOpen_univ sg.contDiffOn j) i (mem_univ y))

private theorem comm_bound (P : Coefficients) {χ f : Scalar} (sc : ContDiff ℝ ∞ χ)
    (sf : ContDiff ℝ ∞ f) (y : V) :
    |cutoffCommutator P χ f y| ≤ (∑ i, ∑ j, |P (.second i j) y|) *
      (‖iteratedFDeriv ℝ 2 χ y‖ * |f y| +
       2 * ‖iteratedFDeriv ℝ 1 χ y‖ * ‖iteratedFDeriv ℝ 1 f y‖) := by
  unfold cutoffCommutator
  rw [sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum _)
  intro i _
  rw [sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum _)
  intro j _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold coefficientTerms
  calc
    _ ≤ (|cartesianPartial i (cartesianPartial j χ) y| * |f y| +
          |cartesianPartial j χ y| * |cartesianPartial i f y|) +
          |cartesianPartial i χ y| * |cartesianPartial j f y| := by
            simp only [← abs_mul]; exact (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    _ ≤ _ := by
      have p := mul_le_mul_of_nonneg_right (d2 sc y i j) (abs_nonneg (f y))
      have q := mul_le_mul (d1 sc y j) (d1 sf y i) (abs_nonneg _) (norm_nonneg _)
      have s := mul_le_mul (d1 sc y i) (d1 sf y j) (abs_nonneg _) (norm_nonneg _)
      change |cartesianPartial i (cartesianPartial j χ) y| * _ ≤ _ at p
      linarith

def layer (x : V) (τ : ℝ) (H : ℝ → ℝ) (j : Fin 3) (f : Scalar) : Scalar :=
  fun y => secondWeight x τ H j y * ‖iteratedFDeriv ℝ j.val f y‖

def weightedAction (P : Coefficients) (x : V) (H : ℝ → ℝ) (f : Scalar) : Scalar :=
  fun y => Real.exp (H (clock x y))*tokamakPrincipalAction P f y

/-- The cutoff constants are universal.  The coefficient sum is required only
on the transition inside the testing ball. No derivative of P enters. -/
theorem radial_commutator_control :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {x : V} {R A H₀ L τ B : ℝ} (P : Coefficients),
    0<A → 0<H₀ → 1≤τ → 0≤B →
    (∀ y, H₀/A ≤ radius x y → radius x y ≤ 2*(H₀/A) → radius x y < R →
      (∑ i, ∑ j, |P (.second i j) y|) ≤ B) →
    ∀ f : Scalar, TokamakPuncturedTest x R f → ∀ y,
    |Real.exp (logProfile L A (clock x y)) *
      cutoffCommutator P (tokamakRadialCutoff x (H₀/A)) f y| ≤
      (B*K/Real.sqrt H₀)*(layer x τ (logProfile L A) 0 f y + layer x τ (logProfile L A) 1 f y) := by
  obtain ⟨C₁,c₁,d₁⟩ := tokamak_radial_cutoff_derivatives 1
  obtain ⟨C₂,c₂,d₂⟩ := tokamak_radial_cutoff_derivatives 2
  refine ⟨4*C₂+4*C₁,by positivity,?_⟩
  intro x R A H₀ L τ B P ap hp tp bn coeff f test y
  let ρ := H₀/A
  have rp : 0<ρ := div_pos hp ap
  let χ := tokamakRadialCutoff x ρ
  have sc : ContDiff ℝ ∞ χ := (tokamak_radial_cutoff_values x rp).1
  let r := radius x y
  let E := Real.exp (logProfile L A (clock x y))
  let G := ‖iteratedFDeriv ℝ 1 f y‖
  have en : 0<E := Real.exp_pos _
  have gn : 0≤G := norm_nonneg _
  have tn : 0<τ := lt_of_lt_of_le zero_lt_one tp
  have sqp := Real.sqrt_pos.mpr hp
  have rhs : 0 ≤ (B*(4*C₂+4*C₁)/Real.sqrt H₀) *
      (layer x τ (logProfile L A) 0 f y + layer x τ (logProfile L A) 1 f y) :=
    mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (second_nonnegative tn ..) (norm_nonneg _))
      (mul_nonneg (second_nonnegative tn ..) (norm_nonneg _)))
  have cb := comm_bound P sc test.1 y
  by_cases supp : y ∈ tsupport f
  · by_cases ann : ρ ≤ r ∧ r ≤ 2*ρ
    · have yr : 0<r := rp.trans_le ann.1
      have caps := coeff y ann.1 ann.2 (test.2.2 supp).2
      have cut₁ : ‖iteratedFDeriv ℝ 1 χ y‖ ≤ 2*C₁/r := by
        apply (d₁ x ρ rp y).trans
        rw [pow_one,div_le_div_iff₀ rp yr]
        nlinarith [mul_le_mul_of_nonneg_left ann.2 c₁]
      have cut₂ : ‖iteratedFDeriv ℝ 2 χ y‖ ≤ 4*C₂/r^2 := by
        apply (d₂ x ρ rp y).trans
        rw [div_le_div_iff₀ (sq_pos_of_pos rp) (sq_pos_of_pos yr)]
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yr.le ann.2 2) c₂]
      have small : |cutoffCommutator P χ f y| ≤ B*((4*C₂/r^2)*|f y| + 2*(2*C₁/r)*G) :=
        cb.trans (mul_le_mul caps (add_le_add (mul_le_mul_of_nonneg_right cut₂ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cut₁ (by norm_num)) gn))
          (by positivity) bn)
      have hsmall : H₀≤A*r := by
        have q := (div_le_iff₀ ap).mp ann.1
        linarith
      have sqrt_le : Real.sqrt H₀ ≤ Real.sqrt (1+A*r) :=
        Real.sqrt_le_sqrt (by linarith)
      have upper₁ : Real.sqrt H₀ * (4*C₂) ≤ (4*C₂+4*C₁)*τ*Real.sqrt (1+A*r) := by
        calc
          _ ≤ (4*C₂+4*C₁) * Real.sqrt (1+A*r) := by
            rw [mul_comm (Real.sqrt H₀)]
            exact mul_le_mul (by linarith) sqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) tp) (Real.sqrt_nonneg _)
      have upper₂ : Real.sqrt H₀ * (4*C₁) ≤ (4*C₂+4*C₁)*Real.sqrt (1+A*r) := by
        rw [mul_comm (Real.sqrt H₀)]
        exact mul_le_mul (by linarith) sqrt_le (Real.sqrt_nonneg _) (by positivity)
      have un := add_le_add (mul_le_mul_of_nonneg_right upper₁ (div_nonneg (abs_nonneg (f y)) (sq_nonneg r)))
        (mul_le_mul_of_nonneg_right upper₂ (div_nonneg gn yr.le))
      have curvature : deriv (deriv (logProfile L A)) (clock x y) = A*r := by
        rw [(log_profile_derivatives L A).2.2]
        simp [clock,r,Real.exp_log yr]
      rw [abs_mul,abs_of_pos en]
      apply (mul_le_mul_of_nonneg_left small en.le).trans
      unfold layer secondWeight
      rw [curvature]
      simp only [Fin.val_zero,Fin.val_one,stage,Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.head_cons,Nat.sub_zero,Nat.reduceSub,norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_one]
      change E*(B*(4*C₂/r^2*|f y|+2*(2*C₁/r)*G)) ≤
        B*(4*C₂+4*C₁)/Real.sqrt H₀*(τ*(E*Real.sqrt (1+A*r))/r^2*|f y|+
        1*(E*Real.sqrt (1+A*r))/r*G)
      calc
        _ ≤ (E*B)*((4*C₂+4*C₁)*τ*Real.sqrt (1+A*r)*(|f y|/r^2)+
          (4*C₂+4*C₁)*Real.sqrt (1+A*r)*(G/r))/Real.sqrt H₀ := by
            rw [le_div_iff₀ sqp]
            convert mul_le_mul_of_nonneg_left un (mul_nonneg en.le bn) using 1
            ring
        _ = _ := by ring
    · have van (j : ℕ) (jp : j≠0) : iteratedFDeriv ℝ j χ y = 0 := by
        apply Classical.byContradiction
        intro nz
        exact ann (tokamak_radial_cutoff_derivative_annulus x rp j jp y nz)
      rw [van 1 (by decide),van 2 (by decide)] at cb
      have z : cutoffCommutator P χ f y = 0 := abs_nonpos_iff.mp (by simpa using cb)
      dsimp only [χ,ρ] at z
      simpa only [z,mul_zero,abs_zero] using rhs
  · have vf : f y=0 := not_mem_tsupport_iff_eventuallyEq.mp supp |>.self_of_nhds
    have dz : iteratedFDeriv ℝ 1 f y=0 := by
      apply Classical.byContradiction
      intro nz
      exact supp ((tsupport_iteratedFDeriv_subset (𝕜 := ℝ) 1) (subset_tsupport _ nz))
    rw [vf,dz] at cb
    have z : cutoffCommutator P χ f y = 0 := abs_nonpos_iff.mp (by simpa using cb)
    dsimp only [χ,ρ] at z
    simpa only [z,mul_zero,abs_zero] using rhs

private theorem layer_lp {x : V} {R τ : ℝ} {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    {f : Scalar} (test : TokamakPuncturedTest x R f) (j : Fin 3) : MemLp (layer x τ H j f) 2 volume := by
  apply compact_lp test.2.1
  · intro y hy
    have yr := (test.2.2 hy).1
    have rc : ContinuousAt (radius x) y := (length_shift x).continuousAt
    have lc : ContinuousAt (clock x) y := (rc.log (ne_of_gt yr)).neg
    have dc := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hH).2).2
    have wc : ContinuousAt (secondWeight x τ H j) y := by
      unfold secondWeight
      exact (continuousAt_const.mul ((Real.continuous_exp.continuousAt.comp (hH.continuous.continuousAt.comp lc)).mul
        ((continuousAt_const.add (dc.continuous.continuousAt.comp lc)).sqrt))).div
        (rc.pow _) (pow_ne_zero _ (ne_of_gt yr))
    exact wc.mul ((test.1.continuous_iteratedFDeriv (m := j.val) (by exact_mod_cast le_top)).continuousAt.norm)
  · intro y hy
    have van : iteratedFDeriv ℝ j.val f y=0 := by
      apply Classical.byContradiction
      intro nz
      exact hy ((support_iteratedFDeriv_subset (𝕜 := ℝ) j.val) nz)
    simp [layer,van]

private theorem sum_cont {x : V} {f : Fin 3 → Scalar} (hf : ∀ i, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i, f i y) x := by
  simpa only [Fin.sum_univ_three] using ((hf 0).add (hf 1)).add (hf 2)

private theorem action_lp {P : Coefficients} {x : V} {R : ℝ} {H : ℝ → ℝ} (hH : Continuous H)
    (pc : ∀ i j y, 0<radius x y → radius x y<R → ContinuousAt (P (.second i j)) y)
    {f : Scalar} (test : TokamakPuncturedTest x R f) : MemLp (weightedAction P x H f) 2 volume := by
  apply compact_lp test.2.1
  · intro y hy
    have ⟨yp,yl⟩ := test.2.2 hy
    have rc : ContinuousAt (radius x) y := (length_shift x).continuousAt
    have lc : ContinuousAt (clock x) y := (rc.log (ne_of_gt yp)).neg
    unfold weightedAction tokamakPrincipalAction
    apply (Real.continuous_exp.continuousAt.comp (hH.continuousAt.comp lc)).mul
    apply sum_cont
    intro i
    apply sum_cont
    intro j
    have s := ((test.1.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := basisVec j)))
    exact (pc i j y yp yl).mul (((s.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := basisVec i))).continuous.continuousAt)
  · intro y hy
    have vd : iteratedFDeriv ℝ 2 f y=0 := by
      apply Classical.byContradiction
      intro nz
      exact hy ((support_iteratedFDeriv_subset (𝕜 := ℝ) 2) nz)
    have d (i j : Fin 3) : derivative (.second i j) f y = 0 :=
      abs_nonpos_iff.mp (by simpa [vd] using d2 test.1 y i j)
    simp [weightedAction,tokamakPrincipalAction,d]

private theorem ltwo_major {f g h : Scalar} (mg : MemLp g 2 volume) (mh : MemLp h 2 volume)
    (major : ∀ y, |f y| ≤ |g y|+|h y|) : ltwo f ≤ ltwo g + ltwo h := by
  have ub := eLpNorm_mono_real (μ := volume) (p := 2) (f := f) (g := fun y => |g y|+|h y|)
    fun y => by simpa only [Real.norm_eq_abs] using major y
  have tri := eLpNorm_add_le mg.norm.1 mh.norm.1 (by norm_num : 1 ≤ (2:ℝ≥0∞))
  change eLpNorm (fun y => |g y|+|h y|) 2 volume ≤ _ at tri
  rw [eLpNorm_norm g,eLpNorm_norm h] at tri
  have b := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨mg.2.ne,mh.2.ne⟩) (ub.trans tri)
  rwa [ENNReal.toReal_add mg.2.ne mh.2.ne] at b

/-- For sector estimates with the same physical D and profile H, require the
three-layer bound only on tests supported inside the named closed sector. -/
def SectorEstimate (P : Coefficients) (x : V) (R τ C : ℝ) (H : ℝ → ℝ) (s : Set V) : Prop :=
  ∀ f : Scalar, TokamakPuncturedTest x R f → tsupport f ⊆ s → ∀ j : Fin 3,
    eLpNorm (layer x τ H j f) 2 volume ≤ ENNReal.ofReal C * eLpNorm (weightedAction P x H f) 2 volume

private theorem absorb_three {u : Fin 3 → ℝ} {s η E : ℝ} (sn : 0≤s) (en : 0≤η)
    (un : ∀ j, 0≤u j) (ep : 0≤E) (budget : 4*s*η≤1)
    (each : ∀ j, u j≤s*(E+η*(u 0+u 1))) (j : Fin 3) : u j ≤ 2*s*E := by
  have ctl := mul_le_mul_of_nonneg_right budget (add_nonneg (un 0) (un 1))
  have low : u 0 + u 1 ≤ 4*s*E := by nlinarith [each 0, each 1]
  have cap := mul_le_mul_of_nonneg_left low (mul_nonneg sn en)
  have rhs := mul_le_mul_of_nonneg_right budget (mul_nonneg sn ep)
  nlinarith [each j]

/-- Gluing on one physical testing ball.  No cutoff or commutator integrability
is postulated. Only the pointwise commutator and sector estimates are inputs. -/
theorem glue_sectors {P : Coefficients} {x : V} {R ρ τ Cₗ Cₕ η : ℝ} {H : ℝ → ℝ}
    (rp : 0<ρ) (tp : 0<τ) (cl : 0≤Cₗ) (ch : 0≤Cₕ) (en : 0≤η) (sm : ContDiff ℝ ∞ H)
    (pc : ∀ i j y, 0<radius x y → radius x y<R → ContinuousAt (P (.second i j)) y)
    (low : SectorEstimate P x R τ Cₗ H {y | radius x y≤2*ρ})
    (high : SectorEstimate P x R τ Cₕ H {y | ρ≤radius x y})
    (comm : ∀ f, TokamakPuncturedTest x R f → ∀ y,
      |Real.exp (H (clock x y))*cutoffCommutator P (tokamakRadialCutoff x ρ) f y| ≤
      η*(layer x τ H 0 f y+layer x τ H 1 f y))
    (budget : 4*(Cₗ+Cₕ)*η≤1) :
    SecondOrderEstimate (tokamakPrincipalAction P) x R τ (2*(Cₗ+Cₕ)) H := by
  intro f test j
  let l := lowPart x ρ f
  let h := highPart x ρ f
  let a := weightedAction P x H f
  let u := fun j : Fin 3 => layer x τ H j f
  let b := fun y => η*(u 0 y+u 1 y)
  have ⟨tl,sl,th,sh⟩ := sector_tests rp test
  have ma : MemLp a 2 volume := action_lp sm.continuous pc test
  have mu (k : Fin 3) : MemLp (u k) 2 volume := layer_lp sm test k
  have mb : MemLp b 2 volume := ((mu 0).add (mu 1)).const_mul η
  have un (k : Fin 3) (y : V) : 0≤u k y := mul_nonneg (second_nonnegative tp ..) (norm_nonneg _)
  have bn (y : V) : 0≤b y := mul_nonneg en (add_nonneg (un 0 y) (un 1 y))
  have bnorm : ltwo b ≤ η*(ltwo (u 0)+ltwo (u 1)) := by
    rw [show ltwo b=η*ltwo (fun y => u 0 y+u 1 y) from ltwo_scale η en _]
    exact mul_le_mul_of_nonneg_left (ltwo_major (mu 0) (mu 1) (fun _ => abs_add_le ..)) en
  have local_rhs (g : Scalar)
      (hpt : ∀ y, |weightedAction P x H g y| ≤ |a y|+b y) :
      ltwo (weightedAction P x H g) ≤ ltwo a + η*(ltwo (u 0)+ltwo (u 1)) :=
    (ltwo_major ma mb (fun y => by simpa only [abs_of_nonneg (bn y)] using hpt y)).trans
      (add_le_add_left bnorm _)
  have cut := tokamak_radial_cutoff_values x rp
  have one (y : V) : tokamakPrincipalAction P l y = (tokamakRadialCutoff x ρ y)*tokamakPrincipalAction P f y+
      cutoffCommutator P (tokamakRadialCutoff x ρ) f y := principal_cutoff P cut.1 test.1 y
  have alt (y : V) : tokamakPrincipalAction P h y =
      (1-tokamakRadialCutoff x ρ y)*tokamakPrincipalAction P f y-
      cutoffCommutator P (tokamakRadialCutoff x ρ) f y := by
    have sum := principal_add P tl.1 th.1 y
    rw [split_eq,one y] at sum
    linarith
  have frac (c q d : ℝ) (cg : 0≤c) (cs : c≤1) : |c*q+d|≤|q|+|d| := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg cg]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) cs) _
  have left := local_rhs l (fun y => by
    have actual : weightedAction P x H l y = tokamakRadialCutoff x ρ y*a y+
        Real.exp (H (clock x y))*cutoffCommutator P (tokamakRadialCutoff x ρ) f y := by
      dsimp only [weightedAction,a]
      rw [one y]; ring
    rw [actual]
    exact (frac _ _ _ (cut.2 y).1 (cut.2 y).2.1).trans (add_le_add_left (comm f test y) _))
  have right := local_rhs h (fun y => by
    have actual : weightedAction P x H h y = (1-tokamakRadialCutoff x ρ y)*a y+
        -(Real.exp (H (clock x y))*cutoffCommutator P (tokamakRadialCutoff x ρ) f y) := by
      dsimp only [weightedAction,a]
      rw [alt y]; ring
    rw [actual]
    apply (frac _ _ _ (sub_nonneg.mpr (cut.2 y).2.1) (sub_le_self _ (cut.2 y).1)).trans
    rw [abs_neg]; exact add_le_add_left (comm f test y) _)
  have sect {g : Scalar} (tg : TokamakPuncturedTest x R g) {C : ℝ} (cn : 0≤C) (k : Fin 3)
      (bound : eLpNorm (layer x τ H k g) 2 volume ≤ ENNReal.ofReal C*eLpNorm (weightedAction P x H g) 2 volume) :
      ltwo (layer x τ H k g) ≤ C*ltwo (weightedAction P x H g) := by
    have dn := (action_lp sm.continuous pc tg).2.ne
    have v := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top dn) bound
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal cn] at v
  have each (k : Fin 3) : ltwo (u k) ≤ (Cₗ+Cₕ)*(ltwo a+η*(ltwo (u 0)+ltwo (u 1))) := by
    have ls := (sect tl cl k (low l tl sl k)).trans (mul_le_mul_of_nonneg_left left cl)
    have hs := (sect th ch k (high h th sh k)).trans (mul_le_mul_of_nonneg_left right ch)
    apply (ltwo_major (layer_lp sm tl k) (layer_lp sm th k) _).trans
    · exact (add_le_add ls hs).trans_eq (by ring)
    · intro y
      have de := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k.val) (x := y)
        (tl.1.of_le (by exact_mod_cast le_top)).contDiffAt (th.1.of_le (by exact_mod_cast le_top)).contDiffAt
      rw [split_eq] at de
      have w := second_nonnegative tp x H k y
      simp only [u,layer,abs_of_nonneg (mul_nonneg w (norm_nonneg _)),de]
      exact (mul_le_mul_of_nonneg_left (norm_add_le ..) w).trans_eq (mul_add ..)
  have real_bound := absorb_three (add_nonneg cl ch) en (fun _ => ENNReal.toReal_nonneg)
    (ENNReal.toReal_nonneg (a := eLpNorm a 2 volume)) budget each j
  have rhs_ne := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 2*(Cₗ+Cₕ))) ma.2.ne
  apply (ENNReal.toReal_le_toReal (mu j).2.ne rhs_ne).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact real_bound

/-- The unshifted logarithmic profile on the whole ball.  Pick the universal K
before picking H₀.  The threshold is independent of A, L, τ and the ball,
provided the stated sector constants and coefficient bound are uniform. -/
theorem physical_two_sector_estimate :
    ∃ K : ℝ, 0≤K ∧ ∀ {x : V} {R A H₀ L τ B Cₗ Cₕ : ℝ} (P : Coefficients),
    0<A → 0<H₀ → 1≤τ → 0≤B → 0≤Cₗ → 0≤Cₕ →
    (∀ i j y, 0<radius x y → radius x y<R → ContinuousAt (P (.second i j)) y) →
    (∀ y, H₀/A≤radius x y → radius x y≤2*(H₀/A) → radius x y<R →
       (∑ i, ∑ j, |P (.second i j) y|) ≤ B) →
    SectorEstimate P x R τ Cₗ (logProfile L A) {y | A*radius x y≤2*H₀} →
    SectorEstimate P x R τ Cₕ (logProfile L A) {y | H₀≤A*radius x y} →
    4*(Cₗ+Cₕ)*(B*K) ≤ Real.sqrt H₀ →
    SecondOrderEstimate (tokamakPrincipalAction P) x R τ (2*(Cₗ+Cₕ)) (logProfile L A) := by
  obtain ⟨K,kn,comm⟩ := radial_commutator_control
  refine ⟨K,kn,?_⟩
  intro x R A H₀ L τ B Cₗ Cₕ P ap hp tp bn cl ch pc coeff low high budget
  apply glue_sectors (div_pos hp ap) (zero_lt_one.trans_le tp) cl ch
    (div_nonneg (mul_nonneg bn kn) (Real.sqrt_nonneg H₀)) (log_profile_derivatives L A).1 pc
  · intro f tf sf
    apply low f tf
    intro y hy
    have h := sf hy
    change radius x y≤2*(H₀/A) at h
    rw [← mul_div_assoc] at h
    have v := (le_div_iff₀ ap).mp h
    change A*radius x y≤2*H₀
    linarith
  · intro f tf sf
    apply high f tf
    intro y hy
    have h := (div_le_iff₀ ap).mp (sf hy)
    change H₀≤A*radius x y
    linarith
  · exact comm P ap hp tp bn coeff
  · rw [← mul_div_assoc,div_le_one (Real.sqrt_pos.mpr hp)]
    exact budget

/-- At an actual axis point the nine nonsymmetrized entries have absolute sum
3. On one physical ball their sum is bounded by 4 and each entry is continuous;
the same α and neighborhood as the second-order system are used. -/
theorem physical_sector_coefficient_ball {B : Field} {p α : Scalar} {O : Set V} {x : V}
    (op : IsOpen O) (mark : x∈O) (az : α x=0)
    (sm : ∀ t, ContDiffOn ℝ ∞ (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) t) O) :
    let P := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
    ∃ R>0, ∀ y, radius x y < R → y∈O ∧ (∀ i j, ContinuousAt (P (.second i j)) y) ∧
      (∑ i, ∑ j, |P (.second i j) y|) ≤ 4 := by
  intro P
  let m := fun y => ∑ i, ∑ j, |P (.second i j) y|
  have reg (y : V) (hy : y∈O) (i j : Fin 3) : ContinuousAt (P (.second i j)) y :=
    ((sm _).contDiffAt (op.mem_nhds hy)).continuousAt
  have mc : ContinuousAt m x := sum_cont fun i => sum_cont fun j => (reg x mark i j).abs
  have atAxis : m x=3 := by
    simp [m,P,tokamakOperatorCoefficients,tokamakOuterCovector,az,Fin.sum_univ_three]
    norm_num
  have small := mc.eventually_lt (continuousAt_const (y := (4:ℝ))) (by rw [atAxis]; norm_num)
  obtain ⟨R,rp,ball⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds mark) (show {y | m y<4}∈𝓝 x from small))
  refine ⟨R,rp,?_⟩
  intro y hy
  have hin : y∈Metric.ball x R := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact (physical_norm_bounds _).1.trans_lt hy
  exact ⟨(ball hin).1,reg y (ball hin).1,(ball hin).2.le⟩

#print axioms sector_tests
#print axioms principal_cutoff
#print axioms radial_commutator_control
#print axioms glue_sectors
#print axioms physical_two_sector_estimate
#print axioms physical_sector_coefficient_ball
end T1TwoSectorGluing
