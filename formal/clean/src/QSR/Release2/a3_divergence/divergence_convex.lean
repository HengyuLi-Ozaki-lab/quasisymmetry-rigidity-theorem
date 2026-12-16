import QSR.Release2.a3_divergence.divergence_convex_jets

/-! Uniform compensated pointwise inequalities before any test is chosen. -/
noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth QSR.ProductPhase Set Filter
open scoped Topology

structure CompensatedBounds (A : MatrixField) (φ : Smooth) (O : Set V) (M K : ℝ) : Prop where
  thin : ∀ x∈O, 1/2<φ x ∧ φ x<2
  zeroth : ∀ x∈O, |DA A (phaseC A φ) x|≤K
  upper : ∀ x∈O, gradSq φ x≤K
  gradient : ∀ x∈O, ∀ w : Smooth,gradSq w x≤gradBulk A φ w x+2*M*energy A w x
  mass : ∀ x∈O, 1≤2*rateB A φ x-2*M*phaseB A φ x

private theorem scalar_floor {H U J m a h lam φ : ℝ}
    (hn : 0≤H) (jn : 0≤J) (mp : 0<m) (low : m≤a) (up : a≤U)
    (dr : h≤H) (l1 : 1≤lam) (scale : 4*H+2*J*U+4≤2*lam*m^2)
    (thinL : 1/2≤φ) (thinU : φ≤2) :
    1≤2*(2*lam^4*φ^3*a^2-lam^3*φ^3*h)-2*(J*lam)*(lam^2*φ*φ*a) := by
  have lp := zero_lt_one.trans_le l1
  have pp : 0<φ := by linarith
  have sq : m^2≤a^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr low) (add_pos (mp.trans_le low) mp).le]
  have main : 2*lam*m^2≤4*lam*φ*a^2 := by
    have one := mul_le_mul_of_nonneg_right thinL (show 0≤4*lam*m^2 by positivity)
    have two := mul_le_mul_of_nonneg_left sq (show 0≤4*lam*φ by positivity)
    nlinarith only [one,two]
  have rate : 2*φ*h≤4*H := by
    nlinarith only [mul_le_mul_of_nonneg_left dr pp.le,mul_le_mul_of_nonneg_right thinU hn]
  have base : 4≤4*lam*φ*a^2-2*φ*h-2*J*a := by
    linarith only [scale,main,rate,mul_le_mul_of_nonneg_left up (show 0≤2*J by positivity)]
  have weight : (1:ℝ)/4≤lam^3*φ^2 := by
    have phsq : (1:ℝ)/4≤φ^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr thinL) (show 0≤φ+1/2 by linarith)]
    nlinarith only [phsq,mul_le_mul_of_nonneg_right (one_le_pow₀ l1 (n:=3)) (sq_nonneg φ)]
  nlinarith only [mul_le_mul_of_nonneg_left base (show 0≤lam^3*φ^2 by positivity),weight]

private theorem lower_gradient (A : MatrixField) (hs : Symmetric A) (S w : Smooth) (x : V)
    {H J k lam : ℝ} (hn : 0≤H) (kp : 0<k) (l1 : 1≤lam) (Jdef : J=(H+1)/k)
    (thin : expScale (-lam) S x≤2) (high : bulkSize A S x≤H)
    (ell : k*normSq (normal w x)≤principal A x (normal w x)) :
    gradSq w x≤gradBulk A (expScale (-lam) S) w x+2*(J*lam)*energy A w x := by
  let φ := expScale (-lam) S
  have pp : 0<φ x := Real.exp_pos _
  have lp := zero_lt_one.trans_le l1
  have jk : J*k=H+1 := by rw [Jdef,div_mul_cancel₀ _ kp.ne']
  have jp : 0<J := Jdef ▸ div_pos (by positivity) kp
  have gr : gradSq w x=normSq (normal w x) := by simp [gradSq,gradProd,total_val,mul_val,normSq,normal,pow_two]
  have gn : 0≤gradSq w x := gr ▸ normSq_pos _
  have energyLower : k*gradSq w x≤energy A w x := by rwa [gr,energy_principal]
  have loss : gradBulk A S w x≤H*gradSq w x :=
    (bulk_upper A S w x).trans (mul_le_mul_of_nonneg_right high gn)
  have cost : lam*φ x*gradBulk A S w x≤2*lam*H*gradSq w x := by
    nlinarith only [mul_le_mul_of_nonneg_left loss (mul_nonneg lp.le pp.le),
      mul_le_mul_of_nonneg_right thin (show 0≤lam*H*gradSq w x by positivity)]
  have gain : 2*lam*(H+1)*gradSq w x≤2*(J*lam)*energy A w x := by
    have h := mul_le_mul_of_nonneg_left energyLower (show 0≤2*(J*lam) by positivity)
    calc 2*lam*(H+1)*gradSq w x=2*(J*lam)*(k*gradSq w x) := by rw [←jk];ring
         _≤_ := h
  rw [bulk_exp A hs S w]
  change _≤4*lam^2*φ x*(along (aGrad A S) w x)^2-lam*φ x*gradBulk A S w x+_
  nlinarith only [cost,gain,mul_le_mul_of_nonneg_right l1 gn,
    show 0≤4*lam^2*φ x*(along (aGrad A S) w x)^2 by positivity,gn]

/-- All sufficiently large lambda work, so one and the same lambda can also
be chosen for another factor. M equals J*lambda with J fixed independently of
lambda; reducing the neighborhood controls the actual exponential range. -/
theorem local_compensated_coefficients (A : MatrixField) (hs : Symmetric A) (S : Smooth) {y : V}
    (level : S y=0) (reg : 0<normSq (normal S y)) {c : ℝ} (cp : 0<c)
    (coercive : ∀ v : V,c*normSq v≤principal A y v) :
    ∃ L>0,∀ lam≥L,∃ (O : Set V) (M K : ℝ),IsOpen O ∧ y∈O ∧ 0≤M ∧ 0≤K ∧
        CompensatedBounds A (expScale (-lam) S) O M K := by
  let k := c/2
  have kp : 0<k := half_pos cp
  let a := phaseB A S
  let h := rateB A S
  have ay : 0<a y := (mul_pos cp reg).trans_le ((coercive (normal S y)).trans_eq (energy_principal A S y).symm)
  let m := a y/2
  let U := a y+1
  let H := |bulkSize A S y| + |h y| +1
  have mp : 0<m := half_pos ay
  have up : 0<U := by dsimp [U];linarith
  have hp : 0<H := by dsimp [H]; positivity
  let J := (H+1)/k
  have jp : 0<J := div_pos (by positivity) kp
  let L := max 1 ((4*H+2*J*U+4)/(2*m^2))
  have l1 : 1≤L := le_max_left .. 
  have nearEll := local_coercive A cp coercive
  have nearCap : ∀ᶠ x in 𝓝 y, bulkSize A S x<H :=
    (bulkSize_continuous A S).continuousAt.eventually_lt continuousAt_const (by dsimp [H];linarith [le_abs_self (bulkSize A S y),abs_nonneg (h y)])
  have nearRate : ∀ᶠ x in 𝓝 y,h x<H :=
    h.regular.continuous.continuousAt.eventually_lt continuousAt_const (by dsimp [H];linarith [le_abs_self (h y),abs_nonneg (bulkSize A S y)])
  have nearLow : ∀ᶠ x in 𝓝 y,m<a x := continuousAt_const.eventually_lt a.regular.continuous.continuousAt (half_lt_self ay)
  have nearUp : ∀ᶠ x in 𝓝 y,a x<U := a.regular.continuous.continuousAt.eventually_lt continuousAt_const (by dsimp [U]; linarith)
  refine ⟨L,zero_lt_one.trans_le l1,?_⟩
  intro lam hl
  let φ := expScale (-lam) S
  have lp := zero_lt_one.trans_le (l1.trans hl)
  have one : φ y=1 := by change Real.exp (-lam*S y)=1; simp [level]
  have thinL : ∀ᶠ x in 𝓝 y,1/2<φ x := continuousAt_const.eventually_lt φ.regular.continuous.continuousAt (by rw [one]; norm_num)
  have thinU : ∀ᶠ x in 𝓝 y,φ x<2 := φ.regular.continuous.continuousAt.eventually_lt continuousAt_const (by rw [one]; norm_num)
  let R := DA A (phaseC A φ)
  let K := |R y| + |gradSq φ y| +1
  have kn : 0≤K := by dsimp [K]; positivity
  have bd : ∀ᶠ x in 𝓝 y, |R x|<K := R.regular.continuous.abs.continuousAt.eventually_lt continuousAt_const
    (by dsimp [K]; linarith [abs_nonneg (gradSq φ y)])
  have bg : ∀ᶠ x in 𝓝 y, gradSq φ x<K := (gradSq φ).regular.continuous.continuousAt.eventually_lt continuousAt_const
    (by dsimp [K]; linarith [le_abs_self (gradSq φ y),abs_nonneg (R y)])
  obtain ⟨O,allx,op,inside⟩ := _root_.mem_nhds_iff.mp
    (nearEll.and (nearCap.and (nearRate.and (nearLow.and (nearUp.and (thinL.and (thinU.and (bd.and bg))))))))
  refine ⟨O,J*lam,K,op,inside,(mul_pos jp lp).le,kn,?_⟩
  constructor
  · intro x hx
    obtain ⟨_,_,_,_,_,f,g,_⟩ := allx hx
    exact ⟨f,g⟩
  · intro x hx
    obtain ⟨_,_,_,_,_,_,_,b,_⟩ := allx hx
    exact b.le
  · intro x hx
    obtain ⟨_,_,_,_,_,_,_,_,b⟩ := allx hx
    exact b.le
  · intro x hx w
    obtain ⟨ell,cap,_,_,_,_,thin,_⟩ := allx hx
    exact lower_gradient A hs S w x hp.le kp (l1.trans hl) rfl thin.le cap.le (ell (normal w x))
  · intro x hx
    obtain ⟨_,_,rate,low,high,thin,thin',_⟩ := allx hx
    have scale : 4*H+2*J*U+4≤2*lam*m^2 := by
      have mul := (div_le_iff₀ (show 0<2*m^2 by positivity)).mp ((le_max_right ..).trans hl)
      linarith
    rw [rate_exp,b_exp]
    simp only [mul_val,cn_val]
    exact scalar_floor hp.le jp.le mp low.le high.le rate.le (l1.trans hl) scale thin.le thin'.le

/-- The physical rank criterion gives the center coercivity and symmetry. -/
theorem rank_compensated_coefficients (d S : Smooth) (e g : Components) {y : V}
    (level : S y=0) (reg : 0<normSq (normal S y)) (small : rankSize d e g y<1) :
    let A := rankMatrix d e g
    ∃ L>0,∀ lam≥L,∃ (O : Set V) (M K : ℝ),IsOpen O ∧ y∈O ∧ 0≤M ∧ 0≤K ∧
      CompensatedBounds A (expScale (-lam) S) O M K := by
  have sy : Symmetric (rankMatrix d e g) := by
    intro i j
    exact (Smooth.mk.injEq ..).mpr (funext (rank_symmetric d e g i j))
  exact local_compensated_coefficients (rankMatrix d e g) sy S level reg
    (sub_pos.mpr small) (rank_lower d e g y)

#print axioms local_compensated_coefficients
#print axioms rank_compensated_coefficients
end QSR.Divergence
