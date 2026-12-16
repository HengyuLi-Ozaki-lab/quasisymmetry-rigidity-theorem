import QSR.TokamakHighCurvature

/-! A ball for the physical principal matrix independent of the large parameter,
and control of the drift created by the conversion from divergence form. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.LocalJet QSR.Target Matrix Filter Set
open scoped ContDiff Topology
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private abs_dot_bound from QSR.TokamakSmoothSymbol
open private len_nonneg from QSR.TokamakRellichPerturbation

theorem drift_direction_bound {A : V → Jet} {x : V} {δ M : ℝ}
    (control : MatrixControl (A x) (fderiv ℝ A x) δ M) (w : V) :
    |drift A x ⬝ᵥ w| ≤ 3*M*cartLength w := by
  let D := fderiv ℝ A x
  have one (i : Fin 3) : |(D (basisVec i) *ᵥ w) i| ≤ M*cartLength w := by
    have unit : cartLength (basisVec i) = 1 := by simp [cartLength,basisVec]
    have t := abs_dot_bound (basisVec i) (D (basisVec i) *ᵥ w)
    rw [unit,one_mul] at t
    have l := control.jacobian (basisVec i) w
    rw [unit,mul_one] at l
    simpa only [basisVec,single_dotProduct,one_mul] using t.trans l
  have eq : drift A x ⬝ᵥ w = ∑ i : Fin 3, (D (basisVec i) *ᵥ w) i := by
    simp only [drift,D,dotProduct,mulVec,Finset.sum_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [eq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (s:=Finset.univ) fun i _ => one i).trans_eq (by simp; ring))

theorem conjugated_drift_bound {A : V → Jet} {φ v : Scalar} {x : V} {δ M : ℝ}
    (control : MatrixControl (A x) (fderiv ℝ A x) δ M) (hf : DifferentiableAt ℝ φ x)
    (hv : DifferentiableAt ℝ v x) :
    |Real.exp (φ x)*(drift A x ⬝ᵥ grad (fun y => Real.exp (-φ y)*v y) x)| ≤
      3*M*(cartLength (grad v x) + |v x| *cartLength (grad φ x)) := by
  let d := drift A x
  have expInv : Real.exp (φ x) * Real.exp (-φ x) = 1 := by simp [Real.exp_neg]
  have formula : Real.exp (φ x)*(d ⬝ᵥ grad (fun y => Real.exp (-φ y)*v y) x) =
      d ⬝ᵥ grad v x - v x*(d ⬝ᵥ grad φ x) := by
    simp_rw [eval_grad]
    rw [(hf.hasFDerivAt.neg.exp.mul hv.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul]
    linear_combination (fderiv ℝ v x d - v x*fderiv ℝ φ x d)*expInv
  rw [formula]
  calc
    _ ≤ |d ⬝ᵥ grad v x| + |v x| *|d ⬝ᵥ grad φ x| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ 3*M*cartLength (grad v x) + |v x| *(3*M*cartLength (grad φ x)) :=
      add_le_add (drift_direction_bound control _) (mul_le_mul_of_nonneg_left (drift_direction_bound control _) (abs_nonneg _))
    _ = _ := by ring

/-- On the high-curvature region eight squared drift errors already fit
inside the half-strength physical energy. -/
theorem radial_drift_absorption {A : V → Jet} {v : Scalar} {o x : V} {L k M : ℝ}
    (control : MatrixControl (A x) (fderiv ℝ A x) (M*cartLength (x-o)) M)
    (hr : 0 < cartLength (x-o)) (small : M*cartLength (x-o) ≤ 1/4)
    (high : 84 ≤ k*cartLength (x-o)) (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o))
    (hv : DifferentiableAt ℝ v x) :
    let r := cartLength (x-o)
    let h := k*r
    let s := L-h
    let φ := radialPhase L k o
    let z := Real.exp (φ x)*(drift A x ⬝ᵥ grad (fun y => Real.exp (-φ y)*v y) x)
    8*z^2 ≤ (h/(2*r^2))*((cartLength (grad v x))^2+(s/r)^2*(v x)^2) := by
  intro r h s φ z
  have hn : 0 ≤ h := by change 84 ≤ h at high; linarith
  obtain ⟨gf,_⟩ := radial_weight_data L k o x hr hn cap
  let X := cartLength (grad v x)
  let Y := |v x| * (s/r)
  have zb : |z| ≤ 3*M*(X+Y) := by
    have w := conjugated_drift_bound control
      ((radial_phase_smooth L k o x hr).differentiableAt (by simp)) hv
    simpa only [gf] using w
  have zz : z^2 ≤ (3*M*(X+Y))^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) zb 2
  have m : 144*M^2*r^2 ≤ h/2 := by
    have n := pow_le_pow_left₀ (mul_nonneg control.bound hr.le) small 2
    change 84 ≤ h at high
    nlinarith only [n,high]
  have b : 8*z^2 ≤ 144*M^2*(X^2+Y^2) := by
    nlinarith only [zz,mul_nonneg (sq_nonneg M) (sq_nonneg (X-Y))]
  have coef : 144*M^2 ≤ h/(2*r^2) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) (pow_pos hr 2))).mpr
    linarith
  have ys : Y^2 = (s/r)^2*(v x)^2 := by dsimp only [Y]; rw [mul_pow,sq_abs,mul_comm]
  have t := b.trans (mul_le_mul_of_nonneg_right coef (add_nonneg (sq_nonneg X) (sq_nonneg Y)))
  rwa [ys] at t

/-- For every sufficiently strong convexification a there is a physical ball
valid for every L>0. All three fourth-order inequalities use this matrix. -/
theorem strongQS_axis_weight_ball {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u) :
    ∃ α : Scalar, ∀ o ∈ closure Ω, grad ψ o = 0 →
      ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ a : ℝ, 128*M+1 ≤ a → ∃ R > 0, R ≤ 1/(2*a) ∧
      ∀ x : V, cartLength (x-o) < R →
        let A := tokamakPrincipalMatrix B p α
        let r := cartLength (x-o)
        x ∈ Ω ∧ TokamakFourthOrderBounds B p α x C ∧ ContDiffAt ℝ ∞ A x ∧
        MatrixControl (A x) (fderiv ℝ A x) (M*r) M ∧ M*r ≤ 1/4 ∧
        ∀ L : ℝ, 0 < L → let h := (a*L)*r; let s := L-h
          0 ≤ h ∧ h ≤ s ∧ 128*M*r*s ≤ h := by
  obtain ⟨α,axis⟩ := strongQS_axis_fourth_order_inequality ho he hq
  refine ⟨α,?_⟩
  intro o ho' hc
  obtain ⟨zero,O,C,op,mark,sub,cp,_,co,loc⟩ := axis o ho' hc
  let A := tokamakPrincipalMatrix B p α
  have sm := tokamak_principal_entries_smooth (fun i j => co (.second i j))
  obtain ⟨ρ,c,scale⟩ := tokamak_principal_scale_on_patch op mark
    (tokamak_principal_matrix_axis B p α zero) sm 1 le_rfl
  let M := 9*c
  have mp : 0 < M := mul_pos (by norm_num) scale.constant
  refine ⟨M,C,mp,cp,?_⟩
  intro a ha
  have ap : 0 < a := by linarith
  refine ⟨min ρ (1/(2*a)),lt_min scale.radius (by positivity),min_le_right _ _,?_⟩
  intro x inBall
  let r := cartLength (x-o)
  have rn : 0 ≤ r := len_nonneg _
  obtain ⟨rad,short⟩ := lt_min_iff.mp inBall
  have hrad : r*(2*a) < 1 := (lt_div_iff₀ (by positivity)).mp short
  have mr : M*r ≤ 1/4 := by
    have b := mul_le_mul_of_nonneg_right ha rn
    nlinarith only [b,hrad,rn,mul_nonneg mp.le rn]
  have member := scale.interior x rad
  have smooth : ContDiffAt ℝ ∞ A x := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (sm i j).contDiffAt (op.mem_nhds member)
  refine ⟨sub member,(loc x member).1,smooth,matrixControl_of_principal_scale scale le_rfl rad
    (smooth.differentiableAt (by simp)),mr,?_⟩
  intro L Lp
  have hn : 0 ≤ (a*L)*r := mul_nonneg (mul_nonneg ap.le Lp.le) rn
  have cap : (a*L)*r ≤ L-(a*L)*r := by nlinarith only [mul_le_mul_of_nonneg_right hrad.le Lp.le]
  have b : 128*M*r*(L-(a*L)*r) ≤ 128*M*r*L :=
    mul_le_mul_of_nonneg_left (sub_le_self _ hn) (by positivity)
  have amp : 128*M ≤ a := by linarith
  refine ⟨hn,cap,b.trans ?_⟩
  nlinarith only [mul_le_mul_of_nonneg_right amp (mul_nonneg rn Lp.le)]

#print axioms drift_direction_bound
#print axioms conjugated_drift_bound
#print axioms radial_drift_absorption
#print axioms strongQS_axis_weight_ball
end QSR.TokamakRellich
