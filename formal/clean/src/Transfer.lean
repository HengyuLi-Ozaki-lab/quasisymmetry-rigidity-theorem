import Radial
import Estimate

/-! From torus data, change of measure and two estimates on the corrected
field to the two alternatives of QSR.Source.SourceBounds.
No integral estimate on the unknown flux error is postulated. -/
noncomputable section
namespace QSR.Slice
open MeasureTheory Set Filter

/-- Radial measure may already include the cutoff, weight and Jacobian. -/
def AngularData (k x d : ℝ) : Prop :=
  ∃ (m K T L : ℝ) (ν : Measure ℝ) (l : ℝ → Leaf m K T L),
    0 < m ∧ (2+4*K^2/m^2)*L ≤ k ∧
    Integrable (fun r => sq haar (l r).δ) ν ∧ Integrable (fun r => sq haar (l r).U) ν ∧
    d = (∫ r, sq haar (l r).δ ∂ν) ∧ x = (∫ r, sq haar (l r).U ∂ν)

theorem AngularData.estimate {k x d : ℝ} (z : AngularData k x d) : d ≤ k*x := by
  obtain ⟨m,K,T,L,ν,l,hm,hk,hd,hx,rfl,rfl⟩ := z
  rw [← integral_const_mul]
  exact integral_mono hd (hx.const_mul k) fun r => ((l r).control hm).2.trans
    (mul_le_mul_of_nonneg_right hk (sq_pos _ _))

variable {m C t : ℝ} (l : Band m C)

def Band.weighted (ρ : ℝ → ℝ) (D : Cylinder) (t : ℝ) :=
  ∫ r in l.a..l.b, ρ r * l.den D t r

theorem split_sq {f g n : Torus → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hn : Continuous n) (h : ∀ y, f y + n y = g y) :
    sq haar f ≤ 2*sq haar g + 2*sq haar n := by
  unfold sq
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    (intC (continuous_const.mul (hg.pow 2))) (intC (continuous_const.mul (hn.pow 2)))]
  refine integral_mono (intC (hf.pow 2)) (intC ((continuous_const.mul (hg.pow 2)).add
    (continuous_const.mul (hn.pow 2)))) fun y => ?_
  dsimp only
  rw [← h]
  nlinarith only [sq_nonneg (f y+2*n y)]

theorem Band.split_control {δ S : Cylinder} {ρ : ℝ → ℝ} {R : ℝ}
    (hδ : Continuous (Function.uncurry δ)) (hs : Continuous (Function.uncurry S))
    (hρ : Continuous ρ) (jac : ∀ r ∈ Icc l.a l.b, 0 ≤ ρ r ∧ ρ r ≤ R)
    (eq : ∀ r ∈ Icc l.a l.b, ∀ y, δ r y + l.N r y = S r y) (t : ℝ) :
    l.weighted ρ δ t ≤ 2*l.weighted ρ S t + 2*R*l.int l.N t := by
  have h₁ := ((continuous_const (y:=(2:ℝ))).mul (hρ.mul (l.cont_den hs t))).intervalIntegrable
    (μ:=volume) l.a l.b
  have h₂ := ((continuous_const (y:=2*R)).mul (l.cont_den l.hn t)).intervalIntegrable
    (μ:=volume) l.a l.b
  unfold weighted Band.int
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h₁ h₂]
  refine intervalIntegral.integral_mono_on l.ab ((hρ.mul (l.cont_den hδ t)).intervalIntegrable _ _)
    (h₁.add h₂) fun r hr => ?_
  have h := split_sq (cont_slice hδ r) (cont_slice hs r) (cont_slice l.hn r) (eq r hr)
  obtain ⟨a,b⟩ := jac r hr
  have w : 0 ≤ l.w t r := (Real.exp_pos _).le
  dsimp only [den]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg a w),
    mul_le_mul_of_nonneg_right b (mul_nonneg w (sq_pos haar (l.N r)))]

/-- S and δ now include the radial cutoff. The comparison of F with
the physical vector field and gradient is still a geometric premise. -/
def RadialData (k t x d g : ℝ) : Prop :=
  ∃ (m C R : ℝ) (l : Band m C) (ρ : ℝ → ℝ) (δ S : Cylinder),
    0 < m ∧ 4*C ≤ m*t ∧ 0 ≤ R ∧
    Continuous (Function.uncurry δ) ∧ Continuous (Function.uncurry S) ∧
    Continuous ρ ∧ (∀ r ∈ Icc l.a l.b, 0 ≤ ρ r ∧ ρ r ≤ R) ∧
    (∀ r ∈ Icc l.a l.b, ∀ y, δ r y + l.N r y = S r y) ∧
    d = l.weighted ρ δ t ∧ 2 * l.weighted ρ S t ≤ k*x ∧
    32*R*l.int l.F t ≤ m^2*k*(x+g+1)

theorem RadialData.estimate {k x d g : ℝ} (ht : 0 ≤ t) (z : RadialData k t x d g) :
    ∃ n : ℝ, d ≤ k*x+n ∧ t^2*n ≤ k*(x+g+1) := by
  obtain ⟨m,C,R,l,ρ,δ,S,hm,big,hr,hδ,hs,hρ,jac,eq,rfl,bs,bf⟩ := z
  refine ⟨2*R*l.int l.N t,(l.split_control hδ hs hρ jac eq t).trans (add_le_add_right bs _),?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  linarith only [bf,mul_le_mul_of_nonneg_left (l.estimate hm ht big) hr]

def SliceData (k t x d s : ℝ) : Prop :=
  t*x ≤ k*(s+1) ∧ (AngularData k x d ∨
    ∃ g : ℝ, g ≤ t*k*(s+1) ∧ RadialData k t x d g)

theorem sourceBounds {k x d s : ℝ} (ht : 0 ≤ t) (z : SliceData k t x d s) :
    Source.SourceBounds k t x d s := by
  refine ⟨z.1,?_⟩
  rcases z.2 with a|⟨g,b,h⟩
  · exact .inl a.estimate
  obtain ⟨n,np,ne⟩ := h.estimate ht
  exact .inr ⟨g,n,b,np,ne⟩

open QSR.Target QSR.LocalJet QSR.Current QSR.Rotation QSR.RotationVariation
open QSR.FluxTransport QSR.Weighted QSR.Collar QSR.GradedFront QSR.OuterPairing QSR.FrontCramer
open Filter Set MeasureTheory
open scoped Topology


open QSR.Source

def SliceFronts (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (a o : V) : Prop :=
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
        SliceData k t (energy volume L φ χ (amp B p a o) t)
          (energy volume L φ χ (act (K a o) ψ) t) (energy volume L φ χ (source a o B p) t)

theorem fronts_of_slices {Ω : Set V} {B : Target.Field} {p ψ : Scalar} {a o : V}
    (f : SliceFronts Ω B p ψ a o) : Fronts Ω B p ψ a o := by
  intro α w side fl ac np c W hc wo level ctrl
  obtain ⟨L,U,φ,χ,η,k,lw,ml,ou,wu,ul,hη,hk,gap,b⟩ := f α w side fl ac np c W hc wo level ctrl
  refine ⟨L,U,φ,χ,η,k,lw,ml,ou,wu,ul,hη,hk,gap,?_⟩
  filter_upwards [b,eventually_ge_atTop (0:ℝ)] with t z ht
  exact ⟨z.1,z.2.1,z.2.2.1,sourceBounds ht z.2.2.2⟩

def SliceInput : Prop :=
  ∀ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field),
    Domain Ω → Equilibrium Ω B p → StrongQS Ω B p ψ u →
    ∀ a o, Integration.Centered Ω ψ a o → SliceFronts Ω B p ψ a o

theorem sourceInput_of_slices (h : SliceInput) : SourceInput := by
  intro O F P f v ho he hq a o cent
  exact fronts_of_slices (h O F P f v ho he hq a o cent)

end QSR.Slice
