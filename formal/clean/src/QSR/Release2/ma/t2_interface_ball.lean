import QSR.TokamakRadialPhase
import QSR.TokamakCutoffDecay
import QSR.TokamakRellichPerturbation
import QSR.TokamakContinuationFront
import QSR.TokamakRegularInterface
import QSR.TokamakRadialCutoff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The local ball for the outward side of a regular flux interface. The ambient
Lean norm is the coordinate supremum norm, while all radii and normal vectors
in the statements below are those of the physical Euclidean metric. -/
noncomputable section
namespace QSR.TokamakInterfaceBall
open QSR.LocalJet QSR.Target QSR.TokamakRellich QSR.RotationVariation Matrix Metric Filter Set
open scoped ContDiff Topology
open private physical_norm_bounds from QSR.TokamakCutoffDecay
open private length_sq length_cont from QSR.TokamakRadialPhase
open private len_add from QSR.TokamakRellichPerturbation

/-- A local second-order remainder estimate, measured in the Euclidean coordinates. -/
theorem flux_taylor_bound {f : Scalar} {z : V} (sf : ContDiffAt ℝ ∞ f z) :
    ∃ M : ℝ, 0<M ∧ ∀ᶠ x in 𝓝 z,
      |f x-f z-(x-z) ⬝ᵥ grad f z| ≤ M * cartLength (x-z)^2 := by
  obtain ⟨K,T,tz,lip⟩ := (sf.fderiv_right (m:=1) (by decide)).exists_lipschitzOnWith
  have ds := ((sf.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by norm_num)).mono
    fun _ h => h.differentiableAt le_rfl
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem tz ds)
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  filter_upwards [ball_mem_nhds z hr] with x hx
  let S := closedBall z ‖x-z‖
  have sz : z∈S := mem_closedBall_self (norm_nonneg _)
  have sx : x∈S := by simp [S,mem_closedBall,dist_eq_norm]
  have inc {v : V} (hv : v∈S) : v∈ball z r := by
    have h : dist v z ≤ ‖x-z‖ := hv
    exact h.trans_lt (by simpa only [mem_ball,dist_eq_norm] using hx)
  have bound (v : V) (hv : v∈S) : ‖fderiv ℝ f v-fderiv ℝ f z‖ ≤ (K:ℝ)*‖x-z‖ := by
    have h := lip.dist_le_mul v (sub (inc hv)).1 z (sub (inc sz)).1
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (show dist v z ≤ ‖x-z‖ from hv) K.coe_nonneg)
  have mvt := (convex_closedBall z ‖x-z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun x hx => (sub (inc hx)).2) bound sz sx
  rw [eval_grad,← Real.norm_eq_abs]
  calc
    _ ≤ (K:ℝ)*‖x-z‖*‖x-z‖ := mvt
    _ ≤ ((K:ℝ)+1)*cartLength (x-z)^2 := by
      have hh := (physical_norm_bounds (x-z)).1
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
      nlinarith only [mul_le_mul_of_nonneg_left hsq K.coe_nonneg,sq_nonneg (cartLength (x-z))]

/-- On the outward side of a regular level, the square of the physical radius
grows at least half as fast as the squared distance from the tangency point.
The normal displacement can be taken arbitrarily small. -/
theorem normal_ball {f : Scalar} {z : V} (sf : ContDiffAt ℝ ∞ f z) (reg : grad f z ≠ 0)
    {cap : ℝ} (cp : 0<cap) :
    ∃ t : ℝ, 0<t ∧ let o := z-t • grad f z
      let r₀ := cartLength (z-o)
      0<r₀ ∧ 2*r₀≤cap ∧
      (∀ᶠ x in 𝓝 z, f z≤f x →
        r₀^2+cartLength (x-z)^2/2 ≤ cartLength (x-o)^2) ∧
      (∀ x, cartLength (x-o)≤r₀ → x≠z → f x<f z) := by
  obtain ⟨M,mp,localBound⟩ := flux_taylor_bound sf
  let n := grad f z
  have np : 0<cartLength n := lt_of_lt_of_le (norm_pos_iff.mpr reg) (physical_norm_bounds _).1
  obtain ⟨b,bp,near⟩ := Metric.mem_nhds_iff.mp localBound
  let bound := min cap (b/2)
  have bpos : 0<bound := lt_min cp (by positivity)
  let t := min (1/(4*M)) (bound/(2*cartLength n))
  have tp : 0<t := lt_min (by positivity) (by positivity)
  have h4 := (le_div_iff₀ (show 0<4*M by positivity)).mp (min_le_left _ _ : t≤1/(4*M))
  have hcap := (le_div_iff₀ (show 0<2*cartLength n by positivity)).mp (min_le_right _ _ : t≤bound/(2*cartLength n))
  change t*(4*M)≤1 at h4
  change t*(2*cartLength n)≤bound at hcap
  let o := z-t • n
  have center : z-o=t • n := by dsimp only [o]; abel
  have radius : cartLength (z-o)=t*cartLength n := by
    have sq : cartLength (z-o)^2=(t*cartLength n)^2 := by
      rw [length_sq,center,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_pow,length_sq]
      ring
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_pos tp np).le).mp sq
  have radcap : 2*cartLength (z-o) ≤ bound := by rw [radius]; linarith only [hcap]
  have estimate (x : V) (rem : |f x-f z-(x-z) ⬝ᵥ grad f z| ≤ M*cartLength (x-z)^2) (outer : f z≤f x) :
      cartLength (z-o)^2+cartLength (x-z)^2/2 ≤ cartLength (x-o)^2 := by
    have dotLow : -(M*cartLength (x-z)^2)≤(x-z) ⬝ᵥ n := by
      have h := (le_abs_self _).trans rem
      dsimp only [n]; linarith only [h,outer]
    have sumsq : cartLength (x-o)^2 =
        cartLength (x-z)^2+2*t*((x-z) ⬝ᵥ n)+cartLength (z-o)^2 := by
      have vec : x-o=(x-z)+(z-o) := by abel
      rw [length_sq,length_sq,length_sq,vec,add_dotProduct,dotProduct_add,dotProduct_add,
        dotProduct_comm (z-o) (x-z),center, dotProduct_smul,smul_eq_mul]
      ring
    change cartLength (z-o)^2+cartLength (x-z)^2/2 ≤ cartLength (x-o)^2
    rw [sumsq]
    nlinarith only [mul_le_mul_of_nonneg_left dotLow tp.le,
      mul_le_mul_of_nonneg_right h4 (sq_nonneg (cartLength (x-z)))]

  refine ⟨t,tp,show 0<cartLength (z-o) from radius ▸ mul_pos tp np,radcap.trans (min_le_left _ _),?_,?_⟩
  · exact localBound.mono fun x hx => estimate x hx
  intro x small distinct
  change cartLength (x-o)≤cartLength (z-o) at small
  by_contra! outer
  have lenSwap : cartLength (o-z)=cartLength (z-o) := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
    change cartLength (o-z)^2=cartLength (z-o)^2
    rw [length_sq,length_sq,show o-z= -(z-o) by abel,neg_dotProduct,dotProduct_neg,neg_neg]
  have len : cartLength (x-z) ≤ 2*cartLength (z-o) := by
    have e := len_add (x-o) (o-z)
    rw [show (x-o)+(o-z)=x-z by abel,lenSwap] at e
    linarith only [e,small]
  have inside : x∈ball z b := by
    rw [mem_ball,dist_eq_norm]
    exact ((physical_norm_bounds _).1.trans (len.trans (radcap.trans (min_le_right _ _)))).trans_lt (by linarith)
  have pos := (norm_pos_iff.mpr (sub_ne_zero.mpr distinct)).trans_le (physical_norm_bounds (x-z)).1
  have smallsq : cartLength (x-o)^2 ≤ cartLength (z-o)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) small 2
  linarith only [estimate x (near inside) outer, sq_pos_of_pos pos,smallsq]

/-- Explicit strict gap for the normalized logarithmic phase on an outer
cutoff annulus. It is uniform in the Carleman parameter. -/
theorem radial_phase_gap {R r₀ r η : ℝ} (rpos : 0<r₀) (rcap : r≤R) (rr : r₀≤r)
    (grow : r₀^2+η^2/2≤r^2) :
    -Real.log r+r/(8*R) ≤ -Real.log r₀+r₀/(8*R)-η^2/(8*R^2) := by
  have rp := rpos.trans_le rr
  have Rp := rp.trans_le rcap
  have hlog := Real.log_le_sub_one_of_pos (div_pos rpos rp)
  rw [Real.log_div rpos.ne' rp.ne'] at hlog
  have ratio : r₀/r-1 = -(r-r₀)/r := by field_simp
  rw [ratio,neg_div] at hlog
  have divb := div_le_div_of_nonneg_left (sub_nonneg.mpr rr) rp rcap
  have logb : (r-r₀)/R ≤ Real.log r-Real.log r₀ := by linarith only [hlog,divb]
  have fact := mul_le_mul_of_nonneg_left (show r+r₀≤2*R by linarith) (sub_nonneg.mpr rr)
  have sep : η^2 ≤ 4*R*(r-r₀) := by nlinarith only [fact,grow]
  have sep' : η^2/(8*R^2) ≤ (r-r₀)/(2*R) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right sep (show 0≤2*R by positivity)]
  have money : (r-r₀)/(2*R)+(r-r₀)/(8*R) ≤ (r-r₀)/R := by
    rw [show (r-r₀)/(2*R) = ((r-r₀)/R)/2 by ring,show (r-r₀)/(8*R) = ((r-r₀)/R)/8 by ring]
    linarith only [div_nonneg (sub_nonneg.mpr rr) Rp.le]
  rw [sub_div r r₀ (8*R)] at money
  linarith only [logb,sep',money]

/-- The radius is twice the distance of the tangent point from the centre.
The actual physical transport field is transverse to this same radial phase;
the outward cutoff gap can be used at any positive cutoff distance. -/
theorem transverse_ball_phase {f : Scalar} {Z : Field} {z : V}
    (sf : ContDiffAt ℝ ∞ f z) (trans : act Z f z≠0) {cap : ℝ} (cp : 0<cap) :
    ∃ t : ℝ, 0<t ∧ let o := z-t • grad f z
      let r₀ := cartLength (z-o)
      let R := 2*r₀
      let φ := radialPhase 1 (1/(8*R)) o
      0<R ∧ R≤cap ∧ act Z φ z≠0 ∧
      (∀ x, cartLength (x-o)≤r₀ → x≠z → f x<f z) ∧
      ∀ᶠ x in 𝓝 z, R/4<cartLength (x-o) ∧ cartLength (x-o)<R ∧
        (f z≤f x → ∀ η : ℝ, 0≤η → η≤cartLength (x-z) → φ x≤φ z-η^2/(8*R^2)) := by
  have reg : grad f z≠0 := by
    intro zero
    apply trans
    change fderiv ℝ f z (Z z)=0
    rw [←eval_grad,zero,dotProduct_zero]
  obtain ⟨t,tp,pos,capR,grow,interior⟩ := normal_ball sf reg cp
  let o := z-t • grad f z
  let r₀ := cartLength (z-o)
  let R := 2*r₀
  let φ := radialPhase 1 (1/(8*R)) o
  change 0<r₀ at pos
  have Rpos : 0<R := by dsimp [R]; positivity
  have center : z-o=t • grad f z := by dsimp [o]; abel
  have slope : -1+(1/(8*R))*r₀ = -(15/16:ℝ) := by
    dsimp only [R]; field_simp [pos.ne']; ring
  have actPhi : act Z φ z = ((-(15/16:ℝ))/r₀^2)*t*act Z f z := by
    change fderiv ℝ φ z (Z z) = _
    rw [←eval_grad,radial_phase_gradient 1 (1/(8*R)) o z pos]
    change (Z z) ⬝ᵥ (((-1+(1/(8*R))*r₀)/r₀^2) • (z-o))=_
    rw [slope,center,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,eval_grad]
    dsimp only [act]; ring
  have phiNZ : act Z φ z≠0 := by
    rw [actPhi]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ pos.ne')) tp.ne') trans
  refine ⟨t,tp,Rpos,capR,phiNZ,interior,?_⟩
  have lo : R/4<r₀ := by dsimp [R]; linarith
  have hi : r₀<R := by dsimp [R]; linarith
  have lower := (length_cont o).continuousAt (x:=z) |>.eventually (Ioi_mem_nhds lo)
  have upper := (length_cont o).continuousAt (x:=z) |>.eventually (Iio_mem_nhds hi)
  filter_upwards [grow,lower,upper] with x hx lx ux
  change R/4<cartLength (x-o) at lx
  change cartLength (x-o)<R at ux
  refine ⟨lx,ux,?_⟩
  intro outside η ep leη
  have step := hx outside
  change r₀^2+cartLength (x-z)^2/2 ≤ cartLength (x-o)^2 at step
  have rbound : r₀≤cartLength (x-o) := le_of_sq_le_sq (by linarith only [step,sq_nonneg (cartLength (x-z))]) (Real.sqrt_nonneg _)
  have sg : r₀^2+η^2/2 ≤ cartLength (x-o)^2 := by linarith only [step,pow_le_pow_left₀ ep leη 2]
  have gap := radial_phase_gap pos ux.le rbound sg
  change -1*Real.log (cartLength (x-o))+(1/(8*R))*cartLength (x-o) ≤
    -1*Real.log r₀+(1/(8*R))*r₀-η^2/(8*R^2)
  convert gap using 1 <;> ring

/-- Exactly the three geometric facts needed by the coupled cutoff: an inner
zero ball, transversal transport, and a uniform loss of phase on the unknown
part of each transition annulus. -/
structure FluxBall (Ω G : Set V) (ψ : Scalar) (Z : Field) (z : V) (α : ℝ)
    (o : V) (R : ℝ) : Prop where
  positive : 0<R
  tangent : R=2*cartLength (z-o)
  transverse : act Z (radialPhase 1 (1/(8*R)) o) z≠0
  inner : ∀ x, cartLength (x-o)≤R/2 → x∈Ω ∧ (x≠z → G∈𝓝 x)
  cutoff : ∀ᶠ x in 𝓝 z, x∈Ω ∧ R/4<cartLength (x-o) ∧ cartLength (x-o)<R ∧
    (|ψ z-α|≤|ψ x-α| → ∀ η : ℝ, 0≤η → η≤cartLength (x-z) →
      radialPhase 1 (1/(8*R)) o x ≤ radialPhase 1 (1/(8*R)) o z-η^2/(8*R^2))

/-- Choose the actual smooth Euclidean cutoff inside any requested PDE
patch. At every nonzero cutoff derivative, of any positive order, the defects
have a zero germ or the phase is below the common strict cutoff threshold. -/
theorem FluxBall.cutoff_in_patch {Ω G P : Set V} {ψ : Scalar} {Z : Field} {z o : V} {α R : ℝ}
    (ballData : FluxBall Ω G ψ Z z α o R) (patch : P∈𝓝 z)
    (lower : ∀ x∈Ω, |ψ x-α| < |ψ z-α| → G∈𝓝 x) :
    ∃ ρ : ℝ, 0<ρ ∧ let χ := tokamakRadialCutoff z ρ
      let φ := radialPhase 1 (1/(8*R)) o
      let b := φ z-ρ^2/(8*R^2)
      b<φ z ∧ HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 z] 1 ∧
      tsupport χ ⊆ P ∧
      (∀ x∈tsupport χ, x∈Ω ∧ R/4<cartLength (x-o) ∧ cartLength (x-o)<R) ∧
      (∀ x∈tsupport χ, b<φ x → (χ =ᶠ[𝓝 x] 1) ∨ G∈𝓝 x) ∧
      ∀ j : ℕ, 0<j → ∀ x : V, iteratedFDeriv ℝ j χ x≠0 → G∈𝓝 x ∨ φ x≤b := by
  obtain ⟨m,mp,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem patch ballData.cutoff)
  let ρ := m/4
  have hp : 0<ρ := by dsimp [ρ]; positivity
  let χ := tokamakRadialCutoff z ρ
  have disk {x : V} (h : cartLength (x-z)≤2*ρ) : x∈Metric.ball z m := by
    rw [mem_ball,dist_eq_norm]
    exact (physical_norm_bounds _).1.trans_lt (h.trans_lt (by dsimp [ρ]; linarith))
  have scut : tsupport χ ⊆ {x | cartLength (x-z)≤2*ρ} := by
    apply closure_minimal _ (isClosed_le (length_cont z) continuous_const)
    intro y hy
    change cartLength (y-z)≤2*ρ
    apply le_of_lt
    by_contra! hh
    exact hy (((tokamak_radial_cutoff_values z hp).2 y).2.2.2 hh)
  have compact : HasCompactSupport χ :=
    (isCompact_closedBall z (2*ρ)).of_isClosed_subset (isClosed_tsupport _) (fun y hy =>
      (physical_norm_bounds (y-z)).1.trans (scut hy))
  have near : χ =ᶠ[𝓝 z] 1 := by
    have small : cartLength (z-z)<ρ := by simpa [cartLength] using hp
    filter_upwards [(length_cont z).continuousAt.eventually (Iio_mem_nhds small)] with y hy
    exact (((tokamak_radial_cutoff_values z hp).2 y).2.2.1 hy.le)
  have loss : 0<ρ^2/(8*R^2) := div_pos (sq_pos_of_pos hp) (mul_pos (by norm_num) (sq_pos_of_pos ballData.positive))
  refine ⟨ρ,hp,sub_lt_self _ loss,compact,(tokamak_radial_cutoff_values z hp).1,near,
    fun x hx => (sub (disk (scut hx))).1,?_,?_,?_⟩
  · intro x hx
    have h := (sub (disk (scut hx))).2
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro x hx above
    have h := (sub (disk (scut hx))).2
    rcases lt_or_ge |ψ x-α| |ψ z-α| with inner|outer
    · exact Or.inr (lower x h.1 inner)
    have small : cartLength (x-z)<ρ := lt_of_not_ge fun big => (not_lt_of_ge (h.2.2.2 outer ρ hp.le big)) above
    left
    filter_upwards [(length_cont z).continuousAt.eventually (Iio_mem_nhds small)] with y hy
    exact (((tokamak_radial_cutoff_values z hp).2 y).2.2.1 hy.le)
  intro j hj x active
  obtain ⟨lo,hi⟩ := tokamak_radial_cutoff_derivative_annulus z hp j hj.ne' x active
  have h := (sub (disk hi)).2
  rcases lt_or_ge |ψ x-α| |ψ z-α| with inner|outer
  · exact Or.inl (lower x h.1 inner)
  exact Or.inr (h.2.2.2 outer ρ hp.le lo)

/-- The squared distance in flux values treats axes at a minimum and at a
maximum alike. The output ball is entirely contained in the physical domain. -/
theorem physical_transverse_flux_ball {Ω G : Set V} {B u : Field} {p ψ : Scalar} {z : V} {α : ℝ}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (inside : z∈Ω) (regular : grad ψ z≠0) (offAxis : 0 < |ψ z-α|)
    (lower : ∀ x∈closure Ω, |ψ x-α| < |ψ z-α| → G∈𝓝 x)
    (nonzero : tokamakGeneratorDot B u z * act B (totalPressure p B) z≠0)
    {cap : ℝ} (cp : 0<cap) :
    let Z : Field := fun y => B y ×₃ grad (totalPressure p B) y
    ∃ t : ℝ, 0<t ∧ let o := z-t • grad (fun y => (ψ y-α)^2) z
      ∃ R : ℝ, R≤cap ∧ FluxBall Ω G ψ Z z α o R := by
  intro Z
  obtain ⟨P,_,profiles⟩ := strongQS_regular_interface_profiles dom equ qs
  obtain ⟨C,profile⟩ := profiles z inside regular
  have tz : act Z ψ z ≠0 := by
    have iden := (tokamak_regular_transverse_transport dom equ qs profile (0:V) (0:V)).1
    change act Z ψ z= -C (ψ z)*act B (totalPressure p B) z at iden
    rw [iden,←profile.self_of_nhds.generator,neg_mul]
    exact neg_ne_zero.mpr nonzero
  let f : Scalar := fun y => (ψ y-α)^2
  have sp := smoothAt_of_near qs.flux.smoothFlux (subset_closure inside)
  have sf : ContDiffAt ℝ ∞ f z := (sp.sub contDiffAt_const).pow 2
  have trans : act Z f z≠0 := by
    have h := (sp.differentiableAt (by simp)).hasFDerivAt.sub_const α
    have df := DFunLike.congr_fun (h.mul h).fderiv (Z z)
    have der : act Z f z=2*(ψ z-α)*act Z ψ z := by
      dsimp only [f,act]
      simp only [pow_two,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at df ⊢
      rw [df]
      ring
    rw [der]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (abs_pos.mp offAxis)) tz
  obtain ⟨b,bp,sub⟩ := Metric.mem_nhds_iff.mp (dom.isOpen.mem_nhds inside)
  obtain ⟨t,tp,positive,small,nz,inner,cut⟩ := transverse_ball_phase sf trans (lt_min cp (by linarith : 0<b/2))
  let o := z-t • grad f z
  let R := 2*cartLength (z-o)
  change R≤min cap (b/2) at small
  refine ⟨t,tp,R,small.trans (min_le_left _ _),⟨positive,rfl,nz,?_,?_⟩⟩
  · intro x hr
    have lenSwap : cartLength (o-z)=cartLength (z-o) := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
      change cartLength (o-z)^2=cartLength (z-o)^2
      rw [length_sq,length_sq,show o-z= -(z-o) by abel,neg_dotProduct,dotProduct_neg,neg_neg]
    have hl : cartLength (x-o)≤cartLength (z-o) := by simpa only [R,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using hr
    have e := len_add (x-o) (o-z)
    rw [show (x-o)+(o-z)=x-z by abel,lenSwap] at e
    have hb : R≤b/2 := small.trans (min_le_right _ _)
    have diam : cartLength (x-z)≤R := by change cartLength (x-z)≤2*cartLength (z-o); linarith only [e,hl]
    have mem : x∈Ω := sub ((physical_norm_bounds _).1.trans_lt (diam.trans_lt (hb.trans_lt (by linarith))) : ‖x-z‖<b)
    refine ⟨mem,fun distinct => lower x (subset_closure mem) ?_⟩
    exact sq_lt_sq.mp (inner x hl distinct)
  · filter_upwards [dom.isOpen.mem_nhds inside,cut] with x hx point
    exact ⟨hx,point.1,point.2.1,fun h => point.2.2 (sq_le_sq.mpr h)⟩

open QSR.Rotation in
/-- If a smooth circular input loses either of its two symmetries, every
transverse point on a single first stopping surface admits the physical cutoff
geometry, with a ball chosen below any prescribed positive length. -/
theorem strongQS_smooth_stopping_balls {Ω : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (equ : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    {v o₀ : V} {r : ℝ} (vn : v≠0) (rp : 0<r)
    (circle : ∀ y : V, (y∈closure Ω ∧ grad ψ y=0) ↔ v ⬝ᵥ (y-o₀)=0 ∧ (y-o₀) ⬝ᵥ (y-o₀)=r)
    (fail : ∃ y∈closure Ω, variation (K v o₀) B y ≠ 0 ∨ act (K v o₀) ψ y ≠ 0) :
    let G := {y : V | variation (K v o₀) B y=0 ∧ act (K v o₀) ψ y=0}
    let Z : Field := fun y => B y ×₃ grad (totalPressure p B) y
    ∃ (α : ℝ) (w : V), let S := {x∈closure Ω | ψ x=ψ w}
      w∈S ∧ G∉𝓝 w ∧ IsCompact S ∧ S⊆Ω ∧ (∀ x∈S, grad ψ x≠0) ∧
      (∀ x∈closure Ω, |ψ x-α| < |ψ w-α| → G∈𝓝 x) ∧
      ∀ z∈S, tokamakGeneratorDot B u z * act B (totalPressure p B) z≠0 →
        ∀ cap : ℝ, 0<cap → ∃ (o : V) (R : ℝ), R≤cap ∧ FluxBall Ω G ψ Z z α o R := by
  intro G Z
  obtain ⟨α,w,onS,bad,compact,ins,regular,pos,inner,_⟩ :=
    strongQS_smooth_circular_stopping_surface dom equ qs vn rp circle fail
  refine ⟨α,w,onS,bad,compact,ins,regular,inner,?_⟩
  intro z hz nonzero cap cp
  have same : ψ z = ψ w := hz.2
  obtain ⟨t,_,R,small,data⟩ := physical_transverse_flux_ball dom equ qs (ins hz) (regular z hz)
    (by simpa only [same] using pos) (by simpa only [same] using inner) nonzero cp
  exact ⟨_,R,small,data⟩

#print axioms flux_taylor_bound
#print axioms normal_ball
#print axioms radial_phase_gap
#print axioms transverse_ball_phase
#print axioms FluxBall.cutoff_in_patch
#print axioms physical_transverse_flux_ball
#print axioms strongQS_smooth_stopping_balls
end QSR.TokamakInterfaceBall
