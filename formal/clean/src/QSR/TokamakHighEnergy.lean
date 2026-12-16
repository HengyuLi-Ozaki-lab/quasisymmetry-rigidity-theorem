import QSR.TokamakHighCurvature

/-! Pointwise high-sector coercivity for the actual compensated multiplier,
including both the mixed derivative and the negative multiplier square. -/
noncomputable section
namespace QSR.TokamakRellich
open QSR.Target QSR.LocalJet Matrix Set MeasureTheory
open scoped Topology ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open private len_sq len_nonneg total_length from QSR.TokamakRellichPerturbation
open private abs_dot_bound from QSR.TokamakSmoothSymbol

private theorem flat_lower {L k : ℝ} {o x : V} (hr : 0 < cartLength (x-o))
    (hh : 0 ≤ k*cartLength (x-o)) (cap : k*cartLength (x-o) ≤ L-k*cartLength (x-o)) (X : V) :
    let r := cartLength (x-o)
    let h := k*r
    let p := L-h
    let φ := radialPhase L k o
    let H := fderiv ℝ (grad φ) x
    let g := grad φ x
    (2*h/r^2)*cartLength X^2 ≤ gradientBulk 1 0 g H ((2*p+h)/r^2) X ∧
      potentialBulk 1 0 g H ((2*p+h)/r^2) = 2*h*p^2/r^4 := by
  intro r h p φ H g
  let n := r⁻¹ • (x-o)
  change 0 ≤ h at hh
  obtain ⟨unit,radial,der⟩ := radial_phase_normalized L k o x hr
  have base := radial_flat_energies (n := n) unit (p := p) (h := h) hr X
  have hp : 0 ≤ p := hh.trans cap
  change g = (-p/r) • n at radial
  have Hval (w : V) : H w = r⁻¹^2 • radialHessian n p h w := der w
  have eG : gradientBulk 1 0 g H ((2*p+h)/r^2) X =
      (2*h*(X ⬝ᵥ X)+(8*p+4*h)*(n ⬝ᵥ X)^2)/r^2 := by
    simpa [gradientBulk,Hval] using base.1
  have eV : potentialBulk 1 0 g H ((2*p+h)/r^2) = 2*h*p^2/r^4 := by
    simp only [potentialBulk,one_mulVec,ContinuousLinearMap.zero_apply,zero_mulVec,dotProduct_zero,
      mul_zero,add_zero,radial,Hval]
    exact base.2
  refine ⟨?_,eV⟩
  rw [eG,len_sq X]
  have good : 0 ≤ (8*p+4*h)*(n ⬝ᵥ X)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  calc
    _ = (2*h*(X ⬝ᵥ X))/r^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right good) (sq_nonneg _)

private theorem multiplier_quadratic {A : Jet} {D : V →L[ℝ] Jet} {δ M : ℝ}
    (c : MatrixControl A D δ M) (small : δ ≤ 1) (z : V) : |z ⬝ᵥ (A *ᵥ z)| ≤ 2*cartLength z^2 := by
  calc
    _ ≤ cartLength z * cartLength (A *ᵥ z) := abs_dot_bound _ _
    _ ≤ cartLength z*(2*cartLength z) := mul_le_mul_of_nonneg_left (total_length c small z) (len_nonneg _)
    _ = _ := by ring

/-- Every term is the actual physical bulk evaluated at x. The threshold and
derivative budget are uniform over test functions and the phase parameter. -/
theorem adapted_high_coercivity {A : V → Jet} {L k M : ℝ} {o x : V} (v : Scalar)
    (hr : 0 < cartLength (x-o)) (high : 84 ≤ k * cartLength (x-o))
    (cap : k * cartLength (x-o) ≤ L-k*cartLength (x-o))
    (budget : 128*M*cartLength (x-o)*(L-k*cartLength (x-o)) ≤ k*cartLength (x-o))
    (da : DifferentiableAt ℝ A x) (sym : (A x).IsSymm)
    (control : MatrixControl (A x) (fderiv ℝ A x) (M*cartLength (x-o)) M) :
    let r := cartLength (x-o)
    let h := k*r
    let p := L-h
    let φ := radialPhase L k o
    let m := adaptedMultiplier A L k o
    h/2*((cartLength (grad v x)/r)^2 + ((p/r^2)*v x)^2) ≤
      bulk A (flux A φ) (energy A φ) m v x - 2*(m x*v x)^2 := by
  intro r h p φ m
  let s := M*r*p
  let q := p/r^2
  let n := r⁻¹ • (x-o)
  let X := grad v x
  let u := cartLength X/r
  let z := q*|v x|
  let m₀ := (2*p+h)/r^2
  let g := grad φ x
  let H := fderiv ℝ (grad φ) x
  let D := fderiv ℝ A x
  change 84 ≤ h at high
  change h ≤ p at cap
  change 128*M*r*p ≤ h at budget
  have hh : 0 ≤ h := by linarith
  have pp : 0 < p := by linarith
  have sn : 0 ≤ s := mul_nonneg (mul_nonneg control.bound hr.le) pp.le
  have qr : 0 ≤ q := div_nonneg pp.le (sq_nonneg _)
  have bs : 128*s ≤ h := by dsimp [s]; linarith only [budget]
  have tiny : M*r ≤ 1/9 := by
    by_contra! bad
    have blow := mul_lt_mul_of_pos_right bad pp
    change (1:ℝ)/9*p < s at blow
    have absurd : p < p := calc
      p = 9*((1:ℝ)/9*p) := by ring
      _ < 9*s := mul_lt_mul_of_pos_left blow (by norm_num)
      _ ≤ 128*s := mul_le_mul_of_nonneg_right (by norm_num) sn
      _ ≤ _ := bs.trans cap
    exact (lt_irrefl p) absurd
  have small : M*r ≤ 1 := tiny.trans (by norm_num)
  have qpos : 0 < r^2 := sq_pos_of_pos hr
  have mpos : 0 ≤ m₀ := div_nonneg (by linarith) qpos.le
  have m0bound : |m₀| ≤ 3*q := by
    rw [abs_of_nonneg mpos]
    have le := div_le_div_of_nonneg_right (show 2*p+h ≤ 3*p by linarith) qpos.le
    convert le using 1; dsimp [m₀,q]; ring
  have shift : |m x-m₀| ≤ 9*M*p/r := adapted_multiplier_bound hr hh cap da sym control
  have smallShift : 9*M*p/r ≤ q := by
    calc
      _ = (9*(M*r))*q := by dsimp [q]; field_simp [hr.ne']; ring
      _ ≤ 1*q := mul_le_mul_of_nonneg_right (by linarith only [tiny]) qr
      _ = _ := one_mul _
  have mBound : |m x| ≤ 4*q := by
    have a : |m x| ≤ |m x-m₀|+|m₀| := by simpa only [sub_add_cancel] using abs_add_le (m x-m₀) m₀
    linarith only [a, shift.trans smallShift, m0bound]
  obtain ⟨gval,Hbound⟩ := radial_weight_data L k o x hr hh cap
  change cartLength g = p/r at gval
  have errs := rellich_radial_scale_errors control small hr pp.le g H Hbound gval.le
    (by convert m0bound using 1; dsimp [q]; ring) X
  obtain ⟨fG,fV⟩ := flat_lower hr hh cap X
  have move := rellich_multiplier_change (A x) D g H (m x) m₀ X
  have shiftG : |gradientBulk (A x) D g H (m x) X-gradientBulk (A x) D g H m₀ X| ≤ 36*s*u^2 := by
    rw [move.1,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (2*(9*M*p/r))*(2*cartLength X^2) := mul_le_mul (mul_le_mul_of_nonneg_left shift (by norm_num))
        (multiplier_quadratic control small X) (abs_nonneg _) (by have := control.bound; positivity)
      _ = _ := by dsimp [s,u]; field_simp [hr.ne']; ring
  have shiftV : |potentialBulk (A x) D g H (m x)-potentialBulk (A x) D g H m₀| ≤ 36*s*q^2 := by
    rw [move.2,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (2*(9*M*p/r))*(2*cartLength g^2) := mul_le_mul (mul_le_mul_of_nonneg_left shift (by norm_num))
        (multiplier_quadratic control small g) (abs_nonneg _) (by have := control.bound; positivity)
      _ = _ := by rw [gval]; dsimp [s,q]; field_simp [hr.ne']; ring
  have eG : |gradientBulk (A x) D g H m₀ X-gradientBulk 1 0 g H m₀ X| ≤ 48*s*u^2 := by
    convert errs.1 using 1; dsimp [s,u]; ring
  have eV : |potentialBulk (A x) D g H m₀-potentialBulk 1 0 g H m₀| ≤ 40*s*q^2 := by
    convert errs.2 using 1; dsimp [s,q]; field_simp [hr.ne']; ring
  have flatG : 2*h*u^2 ≤ gradientBulk 1 0 g H m₀ X := by
    convert fG using 1; dsimp [u]; ring
  have flatV : potentialBulk 1 0 g H m₀ = 2*h*q^2 := by
    convert fV using 1; dsimp [q]; ring
  have lowerG : h*u^2 ≤ gradientBulk (A x) D g H (m x) X := by
    have loss := mul_le_mul_of_nonneg_right (show 84*s ≤ h by linarith) (sq_nonneg u)
    linarith only [flatG,(abs_le.mp eG).1,(abs_le.mp shiftG).1,loss]
  have lowerV : h*q^2 ≤ potentialBulk (A x) D g H (m x) := by
    have loss := mul_le_mul_of_nonneg_right (show 76*s ≤ h by linarith) (sq_nonneg q)
    linarith only [flatV,(abs_le.mp eV).1,(abs_le.mp shiftV).1,loss]
  let derivative := fderiv ℝ (fun y => div (flux A φ) y + m y) x (A x *ᵥ X)
  have derivativeBound : |derivative| ≤ 10*q*u := by
    obtain ⟨unit,_,_⟩ := radial_phase_normalized L k o x hr
    change n ⬝ᵥ n = 1 at unit
    have nl : cartLength n = 1 := by rw [cartLength,unit,Real.sqrt_one]
    have dir := adapted_multiplier_derivative A L k o x (A x *ᵥ X) hr
    change derivative = -(2*p+3*h)/r^3*(n ⬝ᵥ (A x *ᵥ X)) at dir
    rw [dir,abs_mul,abs_div,abs_neg,abs_of_nonneg (by linarith : 0 ≤ 2*p+3*h),abs_of_pos (pow_pos hr 3)]
    have nA : |n ⬝ᵥ (A x *ᵥ X)| ≤ 2*cartLength X := by
      simpa only [nl,one_mul] using (abs_dot_bound n (A x*ᵥX)).trans
        (mul_le_mul_of_nonneg_left (total_length control small X) (len_nonneg n))
    calc
      _ ≤ (5*p/r^3)*(2*cartLength X) := mul_le_mul
        (div_le_div_of_nonneg_right (by linarith) (pow_nonneg hr.le 3)) nA (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [q,u]; field_simp [hr.ne']; ring
  have mix : |2*v x*derivative| ≤ 20*u*z := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ (2*|v x|)*(10*q*u) := mul_le_mul_of_nonneg_left derivativeBound (mul_nonneg (by norm_num) (abs_nonneg _))
      _ = _ := by dsimp [z]; ring
  have zsq : z^2=q^2*(v x)^2 := by simp [z,mul_pow,sq_abs]
  have mcost : 2*(m x*v x)^2 ≤ 32*z^2 := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) mBound 2
    rw [sq_abs] at sq
    have extra := mul_le_mul_of_nonneg_right sq (sq_nonneg (v x))
    rw [zsq]
    nlinarith only [extra]
  have quad := mul_le_mul_of_nonneg_right lowerV (sq_nonneg (v x))
  have grow := mul_nonneg (show 0 ≤ h-84 by linarith) (add_nonneg (sq_nonneg u) (sq_nonneg z))
  have weak : h/2*(u^2+z^2) ≤ gradientBulk (A x) D g H (m x) X +
      potentialBulk (A x) D g H (m x) * (v x)^2 + 2*v x*derivative - 2*(m x*v x)^2 := by
    rw [show h*q^2*(v x)^2 = h*z^2 by rw [zsq]; ring] at quad
    nlinarith only [lowerG,quad,(abs_le.mp mix).1,mcost,grow,sq_nonneg (u-z),sq_nonneg u]
  rw [physical_bulk_split da sym (radial_phase_smooth L k o x hr)]
  change h/2*(u^2+(q*v x)^2) ≤ _
  rwa [show (q*v x)^2 = z^2 by rw [zsq,mul_pow]]

def highDensity (L k : ℝ) (o : V) (v : Scalar) (x : V) : ℝ :=
  let r := cartLength (x-o)
  let h := k*r
  let p := L-h
  h/2*((cartLength (grad v x)/r)^2+((p/r^2)*v x)^2)

open private matrixAction div_smooth away rellich_smooth integrate_near_test from QSR.TokamakRellich
open private length_cont from QSR.TokamakRadialPhase

private theorem bulk_smooth {A : V → Jet} {b : Field} {q m v : Scalar} {x : V}
    (sA : ContDiffAt ℝ ∞ A x) (sb : ContDiffAt ℝ ∞ b x) (sq : ContDiffAt ℝ ∞ q x)
    (sm : ContDiffAt ℝ ∞ m x) (sv : ContDiffAt ℝ ∞ v x) : ContDiffAt ℝ ∞ (bulk A b q m v) x := by
  have g : ContDiffAt ℝ ∞ (grad v) x := coordGradient.contDiff.contDiffAt.comp x (sv.fderiv_right (by simp))
  have F : ContDiffAt ℝ ∞ (flux A v) x := (matrixAction.contDiff.contDiffAt.comp x sA).clm_apply g
  have w := (sb.fderiv_right (m := ∞) (by simp)).clm_apply F
  have dA := (sA.fderiv_right (m := ∞) (by simp)).clm_apply sb
  have dAX := (matrixAction.contDiff.contDiffAt.comp x dA).clm_apply g
  have dt := (((div_smooth sb).add sm).fderiv_right (m := ∞) (by simp)).clm_apply F
  have qe := (sq.fderiv_right (m := ∞) (by simp)).clm_apply sb
  have a := (contDiffAt_const (c := (4:ℝ))).mul ((dotCLM.contDiff.contDiffAt.comp x w).clm_apply g)
  have b' := (contDiffAt_const (c := (2:ℝ))).mul ((dotCLM.contDiff.contDiffAt.comp x g).clm_apply dAX)
  have c := ((contDiffAt_const (c := (2:ℝ))).mul sm).mul ((dotCLM.contDiff.contDiffAt.comp x g).clm_apply F)
  have d := ((contDiffAt_const (c := (2:ℝ))).mul sv).mul dt
  have e := (((contDiffAt_const (c := (2:ℝ))).mul qe).sub (((contDiffAt_const (c := (2:ℝ))).mul sm).mul sq)).mul (sv.pow 2)
  exact ((((a.sub b').add c).add d).add e)

private theorem high_continuous {o x : V} {L k : ℝ} {v : Scalar} (sv : ContDiffAt ℝ ∞ v x)
    (hr : 0 < cartLength (x-o)) : ContinuousAt (highDensity L k o v) x := by
  have r := (length_cont o).continuousAt (x := x)
  have g := coordGradient.contDiff.contDiffAt.comp x (sv.fderiv_right (m := ∞) (by simp))
  have e : Continuous cartLength := Real.continuous_sqrt.comp ((dotCLM.continuous.comp continuous_id).clm_apply continuous_id)
  have kc : ContinuousAt (fun _ : V => k) x := continuousAt_const
  have lc : ContinuousAt (fun _ : V => L) x := continuousAt_const
  have h := kc.mul r
  have p := lc.sub h
  exact (h.div_const 2).mul ((((e.continuousAt.comp g.continuousAt).div r hr.ne').pow 2).add
    (((p.div (r.pow 2) (pow_ne_zero 2 hr.ne')).mul sv.continuousAt).pow 2))

/-- The genuinely integrated estimate controls the gradient and zeroth layers
and retains half the symmetric energy and the full skew energy. All
coefficient and sector hypotheses are localized to the test support. -/
theorem adapted_high_energy {A : V → Jet} {L k M : ℝ} {o : V} {v : Scalar}
    (cw : HasCompactSupport v) (sv : ContDiff ℝ ∞ v)
    (data : ∀ x ∈ tsupport v,
      let r := cartLength (x-o)
      let h := k*r
      let p := L-h
      0 < r ∧ 84 ≤ h ∧ h ≤ p ∧ 128*M*r*p ≤ h ∧
      ContDiffAt ℝ ∞ A x ∧ (A x).IsSymm ∧ MatrixControl (A x) (fderiv ℝ A x) (M*r) M) :
    let φ := radialPhase L k o
    let b := flux A φ
    let q := energy A φ
    (∫ x, (symPart A q v x)^2/2 + (skewPart b v x)^2 + highDensity L k o v x) ≤
      ∫ x, (Real.exp (φ x) * div (flux A (fun y => Real.exp (-φ y)*v y)) x)^2 := by
  intro φ b q
  let m := adaptedMultiplier A L k o
  let S := symPart A q v
  let T := skewPart b v
  let E := bulk A b q m v
  let J := highDensity L k o v
  have obs (x : V) (hx : x ∈ tsupport v) :
      ContDiffAt ℝ ∞ A x ∧ (A x).IsSymm ∧ ContDiffAt ℝ ∞ b x ∧ ContDiffAt ℝ ∞ q x ∧ ContDiffAt ℝ ∞ m x := by
    obtain ⟨positive,_,_,_,sA,symm,_⟩ := data x hx
    have gradφ : ContDiffAt ℝ ∞ (grad φ) x := coordGradient.contDiff.contDiffAt.comp x
      ((radial_phase_smooth L k o x positive).fderiv_right (by simp))
    have sb : ContDiffAt ℝ ∞ b x := (matrixAction.contDiff.contDiffAt.comp x sA).clm_apply gradφ
    exact ⟨sA,symm,sb,(dotCLM.contDiff.contDiffAt.comp x gradφ).clm_apply sb,adapted_multiplier_smooth L k positive sA⟩
  have zero (x : V) (hx : x ∉ tsupport v) : S =ᶠ[𝓝 x] 0 ∧ T =ᶠ[𝓝 x] 0 ∧ E =ᶠ[𝓝 x] 0 ∧
      v =ᶠ[𝓝 x] 0 ∧ J =ᶠ[𝓝 x] 0 := by
    have a := away (A := A) (b := b) (q := q) (m := m) hx
    have vz := not_mem_tsupport_iff_eventuallyEq.mp hx
    refine ⟨a.2.1,a.2.2.1,a.2.2.2,vz,?_⟩
    filter_upwards [vz,vz.fderiv (𝕜 := ℝ)] with y v0 d0
    have gz : grad v y = 0 := by ext i; simp [grad,d0]
    simp [J,highDensity,gz,v0,cartLength]
  have safe : Integrable (fun x => (S x)^2/2+(T x)^2+J x) := by
    apply integrate_near_test cw
    · intro x hx
      obtain ⟨sa,_,sb,sq,sm⟩ := obs x hx
      obtain ⟨_,s,t⟩ := rellich_smooth sa sb sq sm (sv.contDiffAt (x:=x))
      exact ((s.continuousAt.pow 2).div_const 2 |>.add (t.continuousAt.pow 2)).add
        (high_continuous sv.contDiffAt (data x hx).1)
    · intro x hx
      obtain ⟨s,t,_,_,j⟩ := zero x hx
      filter_upwards [s,t,j] with y s0 t0 j0
      simp [s0,t0,j0]
  have old : Integrable (fun x => (S x)^2/2+(T x)^2+E x-2*(m x*v x)^2) := by
    apply integrate_near_test cw
    · intro x hx
      obtain ⟨sa,_,sb,sq,sm⟩ := obs x hx
      obtain ⟨_,s,t⟩ := rellich_smooth sa sb sq sm (sv.contDiffAt (x:=x))
      have ec := (bulk_smooth sa sb sq sm (sv.contDiffAt (x:=x))).continuousAt
      exact ((((s.continuousAt.pow 2).div_const 2).add (t.continuousAt.pow 2)).add ec).sub
        (continuousAt_const.mul ((sm.continuousAt.mul sv.continuous.continuousAt).pow 2))
    · intro x hx
      obtain ⟨s,t,e,w,_⟩ := zero x hx
      filter_upwards [s,t,e,w] with y s0 t0 e0 w0
      simp [s0,t0,e0,w0]
  have compare := integral_mono safe old (fun x => (show S x^2/2+T x^2+J x ≤ S x^2/2+T x^2+E x-2*(m x*v x)^2 by
    by_cases hx : x ∈ tsupport v
    · obtain ⟨rpos,high,cap,budget,sa,symm,control⟩ := data x hx
      have c : J x ≤ E x-2*(m x*v x)^2 := adapted_high_coercivity v rpos high cap budget
        (sa.differentiableAt (by simp)) symm control
      linarith only [c]
    · obtain ⟨_,_,e,w,j⟩ := zero x hx
      simp [e.self_of_nhds,w.self_of_nhds,j.self_of_nhds]))
  apply compare.trans
  apply (rellich_completed_square cw sv obs).trans_eq
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport v
  · obtain ⟨rpos,_,_,_,sa,symm,_⟩ := data x hx
    exact congrArg (fun z : ℝ => z^2) (exponential_conjugation (sa.differentiableAt (by simp)) symm
      (radial_phase_smooth L k o x rpos) (sv.contDiffAt (x:=x))).symm
  · obtain ⟨s,t,_,w,_⟩ := zero x hx
    have z : (fun y => Real.exp (-φ y)*v y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [w] with y hy
      simp [hy]
    have f : flux A (fun y => Real.exp (-φ y)*v y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [z.fderiv (𝕜 := ℝ)] with y hy
      have g : grad (fun y => Real.exp (-φ y)*v y) y = 0 := by ext i; simp [grad,hy]
      simp [flux,g]
    change (S x+T x)^2 = _
    simp [s.self_of_nhds,t.self_of_nhds,div,fieldJet,Matrix.trace,Matrix.diag,f.fderiv_eq (𝕜 := ℝ)]

#print axioms adapted_high_coercivity
#print axioms adapted_high_energy
end QSR.TokamakRellich
