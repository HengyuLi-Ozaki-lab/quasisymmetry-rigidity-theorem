import Source
import Assembly

/-! Pass from estimates with the *actual* div/curl source to CollarBound. -/
noncomputable section
namespace QSR.Source
open QSR.Target QSR.LocalJet QSR.Current QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.Weighted QSR.Collar QSR.GradedFront QSR.OuterPairing QSR.FrontCramer
open Filter Set MeasureTheory
open scoped Topology

variable {Ω : Set V} {B u : Target.Field} {p ψ : Scalar} {x a o : V}
  {φ χ : Scalar} {L : Set V} {c t : ℝ}

def source (a o : V) (B : Target.Field) (p : Scalar) : Scalar := size (corrected (K a o) B p)

theorem source_energy (onL : ∀ y ∈ L, Controlled Ω B p ψ c y)
    (hi : IntegrableOn (density φ χ (source a o B p) t) L volume)
    (hx : IntegrableOn (density φ χ (amp B p a o) t) L volume)
    (hd : IntegrableOn (density φ χ (act (K a o) ψ) t) L volume)
    (ml : MeasurableSet L) :
    energy volume L φ χ (source a o B p) t ≤
      2*c^2 * (energy volume L φ χ (amp B p a o) t + energy volume L φ χ (act (K a o) ψ) t) := by
  unfold energy
  rw [← integral_add hx hd,← integral_const_mul]
  apply setIntegral_mono_on hi ((hx.add hd).const_mul _) ml
  intro y hy
  let U := corrected (K a o) B p
  let z := act (K a o) ψ y
  have e : size U y ≤ c * (‖U y‖ + ‖z‖) := ((onL y hy).2.2 a o).2
  have z0 : 0 ≤ size U y := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have b := pow_le_pow_left₀ z0 e 2
  rw [mul_pow] at b
  have v : (‖U y‖ + ‖z‖)^2 ≤ 2*((‖U y‖)^2+z^2) := by
    rw [← sq_abs z,← Real.norm_eq_abs]
    nlinarith [sq_nonneg (‖U y‖-‖z‖)]
  have m := mul_le_mul_of_nonneg_left
    (b.trans (mul_le_mul_of_nonneg_left v (sq_nonneg c)))
    (mul_nonneg (Real.exp_pos (t*φ y)).le (sq_nonneg (χ y)))
  change Real.exp (t*φ y) * (χ y)^2 * size U y ^ 2 ≤
    2*c^2*(Real.exp (t*φ y)*(χ y)^2*‖U y‖^2 + Real.exp (t*φ y)*(χ y)^2*z^2)
  linarith only [m]

def SourceBounds (k t x d s : ℝ) : Prop :=
  t*x ≤ k*(s+1) ∧
    (d ≤ k*x ∨ ∃ g n : ℝ, g ≤ t*k*(s+1) ∧ d ≤ k*x+n ∧ t^2*n ≤ k*(x+g+1))

theorem convert_bounds {k x d s : ℝ} (hc : 1 ≤ c) (hk : 1 ≤ k) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (_hd : 0 ≤ d) (hs : s ≤ 2*c^2*(x+d)) (b : SourceBounds k t x d s) :
    Bounds (2*k*c^2) t x d := by
  have ke : k ≤ 2*k*c^2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ k) (show 0 ≤ c^2-1 by nlinarith)]
  have val : k*(s+1) ≤ 2*k*c^2*(x+d+1) := by
    nlinarith only [ke,mul_le_mul_of_nonneg_left hs (show 0 ≤ k by linarith)]
  refine ⟨b.1.trans val,?_⟩
  have kx := mul_le_mul_of_nonneg_right ke hx
  rcases b.2 with h|⟨g,n,g₀,d₀,n₀⟩
  · exact Or.inl (h.trans kx)
  by_cases ok : d ≤ k*x
  · exact Or.inl (ok.trans kx)
  have np : 0 < n := by linarith
  have gp : 0 ≤ x+g+1 :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (sq_nonneg t) np.le).trans n₀) (by linarith : 0 < k)
  exact Or.inr ⟨g,n,g₀.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left val ht),
    d₀.trans (by linarith only [kx]), n₀.trans (mul_le_mul_of_nonneg_right ke gp)⟩


def Fronts (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (a o : V) : Prop :=
  ∀ α w, LowerSide Ω B ψ a o α w →
    flatH Ω B ψ w → activeAtEveryPoint Ω B ψ w → ¬HasAngularProfile Ω B p ψ w →
    ∀ (c : ℝ) (W : Set V), 1 ≤ c → IsOpen W → {y ∈ closure Ω | ψ y = ψ w} ⊆ W →
    (∀ y ∈ W, Controlled Ω B p ψ c y) →
    ∃ (L U : Set V) (φ χ : Scalar) (η k : ℝ),
      L ⊆ W ∧ MeasurableSet L ∧ IsOpen U ∧ w ∈ U ∧ U ⊆ L ∧ 0 < η ∧ 1 ≤ k ∧
      (∀ y ∈ U, χ y = 1 ∧ η ≤ φ y) ∧
      ∀ᶠ t in atTop, IntegrableOn (density φ χ (source a o B p) t) L volume ∧
        IntegrableOn (density φ χ (amp B p a o) t) L volume ∧
        IntegrableOn (density φ χ (act (K a o) ψ) t) L volume ∧
        SourceBounds k t (energy volume L φ χ (amp B p a o) t)
          (energy volume L φ χ (act (K a o) ψ) t) (energy volume L φ χ (source a o B p) t)

theorem estimates_of_fronts (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (h : Fronts Ω B p ψ a o) : FrontEstimates Ω B p ψ a o := by
  intro α w side fl ac np
  obtain ⟨c,W,hc,ow,sub,ctrl⟩ := regular_level_control ho he hq side.inside side.regular
  obtain ⟨L,U,φ,χ,η,k,lw,ml,ou,wu,ul,hη,hk,gap,b⟩ :=
    h α w side fl ac np c W hc ow sub ctrl
  have k' : 1 ≤ 2*k*c^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hc)
  refine ⟨L,U,φ,χ,η,2*k*c^2,fun y hy => (ctrl y (lw hy)).1,ou,wu,ul,hη,k',gap,?_⟩
  filter_upwards [b,eventually_ge_atTop (0:ℝ)] with t h ht
  obtain ⟨hi,hx,hd,est⟩ := h
  exact ⟨hx,hd,convert_bounds hc hk ht (energy_nonneg t) (energy_nonneg t)
    (source_energy (fun y hy => ctrl y (lw hy)) hi hx hd ml) est⟩

def SourceInput : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    ∀ a o, Integration.Centered Ω ψ a o → Fronts Ω B p ψ a o

theorem collarBound_of_source (h : SourceInput) : Integration.CollarBound := by
  intro O F P f v ho he hq a o cent
  exact estimates_of_fronts ho he hq (h O F P f v ho he hq a o cent)

open private null_energy from Collar

theorem fronts_of_estimates (ho : Domain Ω) (he : Equilibrium Ω B p) (hq : StrongQS Ω B p ψ u)
    (f : FrontEstimates Ω B p ψ a o) : Fronts Ω B p ψ a o := by
  intro α w side fl ac np c W _ wo sub ctrl
  have ww := wo.mem_nhds (show w ∈ W from sub ⟨subset_closure side.inside,rfl⟩)
  have gm := estimate_germ ho he hq.flux side.inside side.regular (f α w side fl ac np)
  have both : ∀ᶠ y in 𝓝 w, y ∈ W ∧ amp B p a o y = 0 ∧ act (K a o) ψ y = 0 ∧ source a o B p y = 0 := by
    filter_upwards [gm,ww,forward_rotation ho he hq.flux side.inside side.regular a o] with y hy hw pr
    have z := pr hy.1 hy.2
    refine ⟨hw,norm_eq_zero.mpr z,hy.2,le_antisymm ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))⟩
    have e : size (corrected (K a o) B p) y ≤ c*(‖corrected (K a o) B p y‖+‖act (K a o) ψ y‖) :=
      ((ctrl y hw).2.2 a o).2
    simpa only [z,hy.2,norm_zero,add_zero,mul_zero] using e
  obtain ⟨L,hL,lo,hl⟩ := mem_nhds_iff.mp both
  refine ⟨L,L,fun _ => 1,fun _ => 1,1,1,fun _ hy => (hL hy).1,lo.measurableSet,lo,hl,Subset.rfl,
    zero_lt_one,le_rfl,fun _ _ => ⟨rfl,le_rfl⟩, Eventually.of_forall fun t => ?_⟩
  have ex := null_energy lo (f:=amp B p a o) (fun _ hy => (hL hy).2.1) (fun _ => 1) (fun _ => 1) t
  have ed := null_energy lo (f:=act (K a o) ψ) (fun _ hy => (hL hy).2.2.1) (fun _ => 1) (fun _ => 1) t
  have es := null_energy lo (f:=source a o B p) (fun _ hy => (hL hy).2.2.2) (fun _ => 1) (fun _ => 1) t
  refine ⟨es.1,ex.1,ed.1,?_⟩
  rw [ex.2,ed.2,es.2]
  simp [SourceBounds]

def SourceWitnesses : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u → AxisData.Round Ω ψ →
    ∃ χ U, StrongQS Ω B p χ U ∧ ∃ a c, Integration.Centered Ω χ a c ∧ Fronts Ω B p χ a c

theorem witnesses_iff : Integration.WeightedWitnesses ↔ SourceWitnesses := by
  constructor
  · intro est O F P f v ho he hq circ
    obtain ⟨χ,U,q,a,c,cent,e⟩ := est O F P f v ho he hq circ
    exact ⟨χ,U,q,a,c,cent,fronts_of_estimates ho he q e⟩
  · intro est O F P f v ho he hq circ
    obtain ⟨χ,U,q,a,c,cent,e⟩ := est O F P f v ho he hq circ
    exact ⟨χ,U,q,a,c,cent,estimates_of_fronts ho he q e⟩

end QSR.Source
