import QSR.Release2.a3_divergence.divergence_stability_jets
import QSR.Release2.a3_divergence.divergence_uniform

noncomputable section
namespace QSR.Divergence
open QSR.LocalJet QSR.ProductPhase QSR.FrontCarleman QSR.FrontCarleman.Smooth Set Metric Filter
open scoped Topology
open private scalar_floor lower_gradient from QSR.Release2.a3_divergence.divergence_convex

/-- One radius in the reference coordinates works for all small signed dilations,
also controlling the genuine nondivergence correction. The lower-order coefficients
may vary jointly smoothly with the radius. -/
theorem uniform_rescaled_coefficients (A : MatrixField) (hs : Symmetric A) (y : V) (S : Smooth)
    (level : S 0=0) (reg : 0<normSq (normal S 0)) {c : ℝ} (cp : 0<c)
    (elliptic : ∀ v : V,c*normSq v≤principal A y v)
    (v : ℝ→VectorField) (z : ℝ→Smooth) (hv : ∀ j,Joint (fun r => v r j)) (hz : Joint z) :
    ∃ L>0,∀ lam≥L,∃ r>0,∃ M K H : ℝ,0≤M ∧ 0≤K ∧ 0≤H ∧
      ∀ ρ : ℝ, |ρ|<r →
        let Ar := rescaleMatrix A y ρ
        CompensatedBounds Ar (expScale (-lam) S) (ball 0 r) M K ∧
        ∀ x∈ball (0:V) r,coefficientSq (fun j => v ρ j-columnDrift Ar j) (z ρ) x≤H := by
  let Ar := rescaleMatrix A y
  let o : ℝ×V := (0,0)
  let a (q : ℝ×V) := phaseB (Ar q.1) S q.2
  let h (q : ℝ×V) := rateB (Ar q.1) S q.2
  let b (q : ℝ×V) := bulkSize (Ar q.1) S q.2
  obtain ⟨_,_,ca,ch,_,cd⟩ := rescaled_jets A y S
  have ay : 0<a o := by
    have e := (mul_pos cp reg).trans_le (elliptic (normal S 0))
    have eqn : a o=principal A y (normal S 0) := by
      change energy (Ar 0) S 0=_
      rw [energy_principal]
      simp [Ar,ProductPhase.principal,dot,action,rescaleMatrix,rescaleScalar]
    exact eqn ▸ e
  let k := c/2
  let m := a o/2
  let U := a o+1
  let B := |b o|+|h o|+1
  let J := (B+1)/k
  let L := max 1 ((4*B+2*J*U+4)/(2*m^2))
  have kp : 0<k := half_pos cp
  have mp : 0<m := half_pos ay
  have bp : 0<B := by dsimp [B];positivity
  have jp : 0<J := div_pos (by positivity) kp
  have l1 : 1≤L := le_max_left .. 
  have loc := local_coercive A cp elliptic
  have map0 : Tendsto (fun q : ℝ×V => y+q.1 • q.2) (𝓝 o) (𝓝 y) := by
    have hc : Continuous (fun q : ℝ×V => y+q.1 • q.2) := continuous_const.add (continuous_fst.smul continuous_snd)
    simpa only [o,zero_smul,add_zero] using (hc.continuousAt (x:=o)).tendsto
  have nearEll : ∀ᶠ q in 𝓝 o,∀ u : V,k*normSq u≤principal (Ar q.1) q.2 u :=
    loc.filter_mono map0
  have nearCap : ∀ᶠ q in 𝓝 o,b q<B := (rescaled_bulk_continuous A y S).continuousAt.eventually_lt continuousAt_const
    (by dsimp [B];linarith [le_abs_self (b o),abs_nonneg (h o)])
  have nearRate : ∀ᶠ q in 𝓝 o,h q<B := ch.continuous.continuousAt.eventually_lt continuousAt_const
    (by dsimp [B];linarith [abs_nonneg (b o),le_abs_self (h o)])
  have nearLow : ∀ᶠ q in 𝓝 o,m<a q := continuousAt_const.eventually_lt ca.continuous.continuousAt (half_lt_self ay)
  have nearUp : ∀ᶠ q in 𝓝 o,a q<U := ca.continuous.continuousAt.eventually_lt continuousAt_const (by dsimp [U]; linarith)
  let drift (q : ℝ×V) := coefficientSq (fun j => v q.1 j-columnDrift (Ar q.1) j) (z q.1) q.2
  have driftC : Continuous drift :=
    (continuous_finset_sum Finset.univ fun j _ => ((hv j).continuous.sub (cd j).continuous).pow 2).add (hz.continuous.pow 2)
  let H := |drift o|+1
  have nearDrift : ∀ᶠ q in 𝓝 o,drift q<H := driftC.continuousAt.eventually_lt continuousAt_const
    (by dsimp [H]; linarith [le_abs_self (drift o)])
  refine ⟨L,zero_lt_one.trans_le l1,?_⟩
  intro lam hl
  let φ := expScale (-lam) S
  have lp := zero_lt_one.trans_le (l1.trans hl)
  have one : φ o.2=1 := by change Real.exp (-lam*S 0)=1;simp [level]
  have φc : Continuous (fun q : ℝ×V => φ q.2) := φ.regular.continuous.comp continuous_snd
  have thinL : ∀ᶠ q in 𝓝 o,1/2<φ q.2 := continuousAt_const.eventually_lt φc.continuousAt (by rw [one]; norm_num)
  have thinU : ∀ᶠ q in 𝓝 o,φ q.2<2 := φc.continuousAt.eventually_lt continuousAt_const (by rw [one]; norm_num)
  let E (q : ℝ×V) := DA (Ar q.1) (phaseC (Ar q.1) φ) q.2
  let K := |E o|+|gradSq φ o.2|+1
  obtain ⟨ce,cg,_⟩ := rescaled_jets A y φ
  have bd : ∀ᶠ q in 𝓝 o, |E q|<K := ce.continuous.abs.continuousAt.eventually_lt continuousAt_const
    (by dsimp only [K]; linarith [abs_nonneg (gradSq φ o.2)])
  have bg : ∀ᶠ q in 𝓝 o,gradSq φ q.2<K := cg.continuous.continuousAt.eventually_lt continuousAt_const
    (by dsimp only [K]; linarith [le_abs_self (gradSq φ o.2), abs_nonneg (E o)])
  obtain ⟨r,rp,ballBound⟩ := Metric.eventually_nhds_iff_ball.mp
    (nearEll.and (nearCap.and (nearRate.and (nearLow.and (nearUp.and (thinL.and
      (thinU.and (bd.and (bg.and nearDrift)))))))))
  refine ⟨r,rp,J*lam,K,H,(mul_pos jp lp).le,by dsimp [K];positivity,by dsimp [H];positivity,?_⟩
  intro ρ hr
  have pair (x : V) (hx : x∈ball (0:V) r) : (ρ,x)∈ball o r := by
    change max (dist ρ 0) (dist x 0)<r
    exact max_lt (by simpa only [Real.dist_eq,sub_zero] using hr) hx
  refine ⟨?_,fun x hx => (ballBound (ρ,x) (pair x hx)).2.2.2.2.2.2.2.2.2.le⟩
  constructor
  · intro x hx
    obtain ⟨_,_,_,_,_,l,u,_⟩ := ballBound (ρ,x) (pair x hx)
    exact ⟨l,u⟩
  · intro x hx
    obtain ⟨_,_,_,_,_,_,_,d,_⟩ := ballBound (ρ,x) (pair x hx)
    exact d.le
  · intro x hx
    obtain ⟨_,_,_,_,_,_,_,_,g,_⟩ := ballBound (ρ,x) (pair x hx)
    exact g.le
  · intro x hx w
    obtain ⟨ell,cap,_,_,_,_,thin,_⟩ := ballBound (ρ,x) (pair x hx)
    exact lower_gradient _ (rescale_symmetric hs y ρ) S w x bp.le kp (l1.trans hl) rfl thin.le cap.le (ell (normal w x))
  · intro x hx
    obtain ⟨_,_,rate,low,high,thin,thin',_⟩ := ballBound (ρ,x) (pair x hx)
    have scale : 4*B+2*J*U+4≤2*lam*m^2 := by
      have mul := (div_le_iff₀ (show 0<2*m^2 by positivity)).mp ((le_max_right ..).trans hl)
      linarith
    rw [rate_exp,b_exp]
    simp only [mul_val,cn_val]
    exact scalar_floor bp.le jp.le mp low.le high.le rate.le (l1.trans hl) scale thin.le thin'.le

/-- With the phase, reference ball, Carleman constant and threshold fixed first,
the non-divergence operator has a single two-layer estimate for every small signed scale. -/
theorem uniform_rescaled_estimate (A : MatrixField) (hs : Symmetric A) (y : V) (S : Smooth)
    (level : S 0=0) (reg : 0<normSq (normal S 0)) {c : ℝ} (cp : 0<c)
    (elliptic : ∀ v : V,c*normSq v≤principal A y v)
    (v : ℝ→VectorField) (z : ℝ→Smooth) (hv : ∀ j,Joint (fun r => v r j)) (hz : Joint z) :
    ∃ L>0,∀ lam≥L,∃ r>0,∃ C T : ℝ,0<C ∧ 1≤T ∧
      ∀ ρ : ℝ, |ρ|<r → ∀ f : Smooth,CS f → tsupport f.value⊆ball (0:V) r → ∀ t≥T,
        let φ := expScale (-lam) S
        t^3*weighted t φ (square f)+t*weighted t φ (gradSq f) ≤
          C*weighted t φ (square (fullOperator (rescaleMatrix A y ρ) (v ρ) (z ρ) f)) := by
  obtain ⟨L,lp,allr⟩ := uniform_rescaled_coefficients A hs y S level reg cp elliptic v z hv hz
  refine ⟨L,lp,?_⟩
  intro lam hl
  obtain ⟨r,rp,M,K,H,_,kn,_,bounds⟩ := allr lam hl
  let I := {ρ : ℝ // |ρ|<r}
  obtain ⟨C,T,cp,tp,est⟩ := uniform_full_estimate
    (fun ρ : I => rescaleMatrix A y ρ.val) (fun ρ : I => v ρ.val) (fun ρ : I => z ρ.val)
    (expScale (-lam) S) (ball 0 r) kn (fun ρ => rescale_symmetric hs y ρ.val)
    (fun ρ => (bounds ρ.val ρ.property).1) (fun ρ => (bounds ρ.val ρ.property).2)
  exact ⟨r,rp,C,T,cp,tp,fun ρ hr => est ⟨ρ,hr⟩⟩

/-- The genuine Hessian principal factor with no first- or zeroth-order input. -/
theorem uniform_rescaled_hessian (A : MatrixField) (hs : Symmetric A) (y : V) (S : Smooth)
    (level : S 0=0) (reg : 0<normSq (normal S 0)) {c : ℝ} (cp : 0<c)
    (elliptic : ∀ v : V,c*normSq v≤principal A y v) :
    ∃ L>0,∀ lam≥L,∃ r>0,∃ C T : ℝ,0<C ∧ 1≤T ∧
      ∀ ρ : ℝ, |ρ|<r → ∀ f : Smooth,CS f → tsupport f.value⊆ball (0:V) r → ∀ t≥T,
        let φ := expScale (-lam) S
        t^3*weighted t φ (square f)+t*weighted t φ (gradSq f) ≤
          C*weighted t φ (square (hessianOperator (rescaleMatrix A y ρ) f)) := by
  obtain ⟨L,lp,al⟩ := uniform_rescaled_estimate A hs y S level reg cp elliptic
    (fun _ _ => cn 0) (fun _ => cn 0) (fun _ => contDiff_const) contDiff_const
  refine ⟨L,lp,?_⟩
  intro lam hl
  obtain ⟨r,rp,C,T,pos,threshold,est⟩ := al lam hl
  refine ⟨r,rp,C,T,pos,threshold,?_⟩
  intro ρ hr f fc supp t ht
  have actual : fullOperator (rescaleMatrix A y ρ) (fun _ => cn 0) (cn 0) f=hessianOperator (rescaleMatrix A y ρ) f := by
    apply (Smooth.mk.injEq ..).mpr
    funext x
    change fullOperator _ _ _ f x=hessianOperator _ f x
    simp only [fullOperator,lowerTerm,along,total_val,add_val,mul_val,cn_val,zero_mul,Finset.sum_const_zero,add_zero]
  simpa only [actual] using est ρ hr f fc supp t ht

#print axioms uniform_rescaled_coefficients
#print axioms uniform_rescaled_estimate
#print axioms uniform_rescaled_hessian
end QSR.Divergence
