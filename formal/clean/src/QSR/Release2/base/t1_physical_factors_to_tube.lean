import QSR.Release2.base.t1_low_sector_adapter

/-! A single radius for the actual two-factor T1 argument at an axis point.
The physical matrix is built from the coefficient α already supplied by the
fourth-order system. All second-order gains precede the choice of a and R. -/
noncomputable section
namespace T1PhysicalFactorsToTube
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.TokamakScalarCommutator QSR.RotationVariation
open QSR.Rotation T1ProductAssembly T1TwoSectorGluing T1LowSectorAdapter
open Set Matrix Metric Filter
open scoped ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- Uniformity needed of the shifted flat factor. The ball and the initial
integer may depend on the convexification; the gain must be fixed first. -/
def ShiftedFlatFamily (CI : ℝ) : Prop :=
  ∀ (o : V) (a : ℝ), 0<a → ∃ R>0, ∃ n₀ : ℕ, ∀ n : ℕ, n₀≤n → ∀ k,
    SecondOrderEstimate tokamakLaplacian o R n CI
      (shiftedProfile ((n:ℝ)+1/4) (a*((n:ℝ)+1/4)) k)

/-- The high factor on its physical ball, with all its coefficient hypotheses
kept on the same α as the low sector and the fourth-order inequality. -/
def HighPhysicalFamily (CH : ℝ) : Prop :=
  ∀ {B : Field} {p α : Scalar} {o : V} {n : ℕ} {a R M H₀ : ℝ},
    3≤n → 0<a → (a*((n:ℝ)+1/4))*R≤n/4 → 84≤H₀ →
    (∀ x, radius o x<R → let A := tokamakPrincipalMatrix B p α; let r := radius o x
      let h := (a*((n:ℝ)+1/4))*r
      ContDiffAt ℝ ∞ A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*r) M ∧
        M*r≤1/4 ∧ 128*M*r*(((n:ℝ)+1/4)-h)≤h) →
    SectorEstimate (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)) o R n CH
      (logProfile ((n:ℝ)+1/4) (a*((n:ℝ)+1/4))) {x | H₀≤(a*((n:ℝ)+1/4))*radius o x}

private theorem smaller {D : Scalar → Scalar} {o : V} {R S τ C : ℝ} {H : ℝ → ℝ}
    (rs : R≤S) (big : SecondOrderEstimate D o S τ C H) :
    SecondOrderEstimate D o R τ C H := fun f test =>
  big f ⟨test.1,test.2.1,fun _ hy => ⟨(test.2.2 hy).1,((test.2.2 hy).2).trans_le rs⟩⟩

private theorem patch_from_two_families {CH CI : ℝ} (ch : 0≤CH) (ci : 0<CI)
    (high : HighPhysicalFamily CH) (inner : ShiftedFlatFamily CI)
    {B : Field} {p α : Scalar} {o : V} {O : Set V} {K₄ : ℝ}
    (op : IsOpen O) (mark : o∈O) (kp : 0<K₄) (az : α o=0)
    (sm : ∀ t, ContDiffOn ℝ ∞ (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α) t) O) :
    TokamakScalarEstimateOnPatch (tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)) K₄ o O := by
  let P := tokamakOperatorCoefficients B 1 (tokamakOuterCovector B p α)
  let A := tokamakPrincipalMatrix B p α
  have sa := tokamak_principal_entries_smooth (fun i j=>sm (.second i j))
  obtain ⟨ρ,c,scale⟩ := tokamak_principal_scale_on_patch op mark (tokamak_principal_matrix_axis B p α az) sa 1 le_rfl
  obtain ⟨D,dp,pb⟩ := physical_sector_coefficient_ball op mark az sm
  let M := 9*c
  have mp : 0<M := mul_pos (by norm_num) scale.constant
  have ma (x : V) (hx : radius o x<ρ) :
      ContDiffAt ℝ ∞ A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*radius o x) M := by
    have sx : ContDiffAt ℝ ∞ A x := contDiffAt_pi.mpr (fun i => contDiffAt_pi.mpr (fun j =>
      (sa i j).contDiffAt (op.mem_nhds (scale.interior x hx))))
    exact ⟨sx,matrixControl_of_principal_scale scale le_rfl hx (sx.differentiableAt (by simp))⟩
  obtain ⟨K,kn,glue⟩ := physical_two_sector_estimate
  let Cₗ : ℝ := 67200
  let C := 15*(2*(Cₗ+CH))*CI
  have cp : 0<C := by dsimp only [C,Cₗ]; positivity
  let z := 4*(Cₗ+CH)*(4*K)
  let H₀ := max 84 (z^2)
  have start : 84≤H₀ := le_max_left _ _
  have hp : 0<H₀ := by linarith
  have budget_glue : 4*(Cₗ+CH)*(4*K)≤Real.sqrt H₀ :=
    (le_abs_self z).trans ((Real.sqrt_sq_eq_abs z) ▸ Real.sqrt_le_sqrt (le_max_right _ _))
  let F : ℝ := 3*(5600:ℝ)^2
  have fn : 0≤F := by norm_num [F]
  let a := max (4*C*(120*K₄)) (max (128*M+1) (6*M*Real.sqrt F*Real.sqrt (2*H₀)))
  have curve : 4*C*(120*K₄)≤a := le_max_left _ _
  have dom₁ : 128*M+1≤a := (le_max_left _ _).trans (le_max_right _ _)
  have dom₂ : 6*M*Real.sqrt F*Real.sqrt (2*H₀)≤a := (le_max_right _ _).trans (le_max_right _ _)
  have ap : 0<a := by linarith
  have budget_low : 36*F*(M/a*Real.sqrt (2*H₀))^2≤1 := by
    have eqn : 36*F*(M/a*Real.sqrt (2*H₀))^2=(6*M*Real.sqrt F*Real.sqrt (2*H₀))^2/a^2 := by
      rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt fn]; ring
    rw [eqn,div_le_one (sq_pos_of_pos ap)]
    exact pow_le_pow_left₀ (by positivity) dom₂ 2
  obtain ⟨I,ip,nᵢ,inn⟩ := inner o a ap
  let R := min ρ (min D (min I (1/(8*a))))
  have rp : 0<R := lt_min scale.radius (lt_min dp (lt_min ip (by positivity)))
  have rρ : R≤ρ := min_le_left _ _
  have rD : R≤D := (min_le_right _ _).trans (min_le_left _ _)
  have rI : R≤I := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have rsmall : R≤1/(8*a) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have aR : a*R≤1/8 := by
    have ss := (le_div_iff₀ (show 0<8*a by positivity)).mp rsmall
    linarith
  apply patch_of_model_estimate (N₀ := max 3 nᵢ) op mark kp.le cp ap rp curve
  intro n nbig L
  have num : 3≤n := (le_max_left _ _).trans nbig
  have nreal : (3:ℝ)≤n := by exact_mod_cast num
  have tn : (1:ℝ)≤n := by linarith
  have lp : 0<L := by dsimp [L]; linarith
  have ak := mul_pos ap lp
  have cap : a*L*R≤(n:ℝ)/4 := by
    have tmp := mul_le_mul_of_nonneg_right aR lp.le
    dsimp only [L] at tmp ⊢
    nlinarith only [tmp,nreal]
  have mdata (x : V) (hx : radius o x<R) :
      ContDiffAt ℝ ∞ A x ∧ MatrixControl (A x) (fderiv ℝ A x) (M*radius o x) M :=
    ma x (hx.trans_le rρ)
  have lower := low_sector_estimate (B := B) (p := p) (α := α) (o := o) num ap rp cap budget_low
    (fun x hx=> ⟨(mdata x hx).1.continuousAt,(mdata x hx).2⟩)
  have upper := high (B := B) (p := p) (α := α) (o := o) (M := M) num ap cap start (fun x hx => by
    let r := radius o x
    have rn : 0≤r := Real.sqrt_nonneg _
    have ar := (mul_le_mul_of_nonneg_left hx.le ap.le).trans aR
    have mr := mul_le_mul_of_nonneg_right dom₁ rn
    have mm : M*r≤1/4 := by
      change (128*M+1)*r≤a*r at mr
      change a*r≤1/8 at ar
      nlinarith only [mr,ar,rn]
    have hn : 0≤a*L*r := mul_nonneg ak.le rn
    have ms : 128*M*r*(L-a*L*r) ≤ a*L*r := by
      calc
        _ ≤ 128*M*r*L := mul_le_mul_of_nonneg_left (sub_le_self L hn) (by positivity)
        _ ≤ _ := by
          have m := mul_le_mul_of_nonneg_right (show 128*M≤a by linarith) (mul_nonneg rn lp.le)
          nlinarith only [m]
    exact ⟨(mdata x hx).1,(mdata x hx).2,mm,ms⟩)
  have combined := glue P ak hp tn (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤Cₗ) ch
    (fun i j y _ hy => (pb y (hy.trans_le rD)).2.1 i j)
    (fun y _ _ hy=> (pb y (hy.trans_le rD)).2.2) lower upper budget_glue
  exact product_carleman (zero_lt_one.trans_le tn) ak.le (by dsimp only [Cₗ]; positivity) ci.le combined
    (fun k=>smaller rI (inn n ((le_max_right _ _).trans nbig) k))

/-- A single true tube for smooth circular-axis Revision 4 fields, conditional
on just the two named physical second-order families. -/
theorem tube_of_two_families {CH CI : ℝ} (ch : 0≤CH) (ci : 0<CI)
    (high : HighPhysicalFamily CH) (inner : ShiftedFlatFamily CI)
    {Ω : Set V} {B u : Field} {p ψ : Scalar} (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    {v o : V} {R₂ : ℝ} (vn : v≠0) (rp : 0<R₂)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o)=0 ∧ (y-o) ⬝ᵥ (y-o)=R₂) :
    ∃ ε : ℝ, 0<ε ∧ ∀ x∈closure Ω, grad ψ x=0 → ∀ y : V,
      (y-x) ⬝ᵥ (y-x)≤ε^2 → y∈Ω ∧ variation (K v o) B y=0 := by
  apply strongQS_tube_of_scalar_carleman ho he hq vn rp circle
  intro α x _ _ az O K₄ op mark _ kp sm _
  exact patch_from_two_families ch ci high inner op mark kp az sm

#print axioms tube_of_two_families
end T1PhysicalFactorsToTube
