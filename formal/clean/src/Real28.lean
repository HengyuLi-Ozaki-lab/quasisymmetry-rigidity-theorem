import Assembly27
import Bridge28

/-! Analytic representatives of the measured arclength functions on the
whole real line. The bridge only divides by functions without real zeros.
Its target is the fraction field, and the target derivation is δ. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1450000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

def realInclusion : ℝ →+* K := (algebraMap ℂ K).comp Complex.ofRealHom

def realRel (h : Ready u m) (q : m.interval → ℝ) (z : K) : Prop :=
  ∃ a : R, inc a = z ∧ ∀ s, a.val s = (Lead.sample h q s : ℂ)

def realBridge (h : Ready u m) : Transport.Bridge m.interval K where
  rel := realRel h
  map := realInclusion
  base c := ⟨algebraMap ℂ R (c:ℂ),inc.commutes _,fun _ => rfl⟩
  add := by
    rintro f g x y ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    refine ⟨a+b,map_add inc a b,fun s => ?_⟩
    change a.val s + b.val s = ↑(Lead.sample h f s + Lead.sample h g s)
    rw [ha,hb,Complex.ofReal_add]
  sub := by
    rintro f g x y ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    refine ⟨a-b,map_sub inc a b,fun s => ?_⟩
    change a.val s - b.val s = ↑(Lead.sample h f s - Lead.sample h g s)
    rw [ha,hb,Complex.ofReal_sub]
  mul := by
    rintro f g x y ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    refine ⟨a*b,map_mul inc a b,fun s => ?_⟩
    change a.val s * b.val s = ↑(Lead.sample h f s * Lead.sample h g s)
    rw [ha,hb,Complex.ofReal_mul]
  neg := by
    rintro f x ⟨a,rfl,ha⟩
    refine ⟨-a,map_neg inc a,fun s => ?_⟩
    change -a.val s = ↑(-Lead.sample h f s)
    rw [ha,Complex.ofReal_neg]
  div := by
    rintro f g x y ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩ nz
    have nb (s : ℝ) : b.val s ≠ 0 := by rw [hb]; exact Complex.ofReal_ne_zero.mpr (nz _)
    let c : R := ⟨fun s => (b.val s)⁻¹,fun s => (analytic b s).inv (nb s)⟩
    have prod : c*b = 1 := Subtype.ext (funext fun s => inv_mul_cancel₀ (nb s))
    have e : inc c * inc b = 1 := by rw [← map_mul,prod,map_one]
    refine ⟨a*c,by rw [map_mul,eq_inv_of_mul_eq_one_left e,div_eq_mul_inv],fun s => ?_⟩
    change a.val s * (b.val s)⁻¹ = ↑(Lead.sample h f s / Lead.sample h g s)
    rw [ha,hb,Complex.ofReal_div,div_eq_mul_inv]
  vanish := by
    rintro f x ⟨a,rfl,ha⟩ z
    have eq : a = 0 := by
      apply Subtype.ext
      funext s
      change a.val s = 0
      rw [ha,Lead.sample,z,Complex.ofReal_zero]
    rw [eq,map_zero]

theorem real_rate (h : Ready u m) {q : m.interval → ℝ} {z : K}
    (e : (realBridge h).rel q z) : (realBridge h).rel (m.D q) (δ z) := by
  obtain ⟨a,rfl,ea⟩ := e
  refine ⟨D a,(δ_inc a).symm,fun s => ?_⟩
  have ds : DifferentiableAt ℝ (Lead.sample h q) s := by
    have de : Lead.sample h q = Complex.re ∘ a.val := by
      funext t
      rw [Function.comp_apply,ea,Complex.ofReal_re]
    rw [de]
    exact Complex.reCLM.differentiableAt.comp s (analytic a s).differentiableAt
  change deriv a.val s = (m.D q (Lead.center h s) : ℂ)
  rw [funext ea,Lead.center_rate]
  exact ds.hasDerivAt.ofReal_comp.deriv

def domainParams (h : Ready u m) (r : Remaining) : Params K Unit :=
  let k := inc (curvature h)
  let j := inc (shear h)
  let a := realInclusion m.a
  let b := realInclusion m.b
  let l := realInclusion m.lam
  let τ := (a/k^2-k^2*(b+a*j^2+δ j)+l)/2-a/k^2
  ⟨fun _ => k,fun _ => j,fun _ => τ,fun f _ => δ (f ()),a,b,l,
    realInclusion r.K₀,realInclusion r.C₂,realInclusion r.n₂,
    fun i => realInclusion (r.p₂ i),fun i => realInclusion (r.m₂ i),
    fun i => realInclusion (r.f₃ i),fun i => realInclusion (r.m₃ i),
    fun i => realInclusion (r.f₄ i)⟩

theorem domain_data (h : Ready u m) (r : Remaining) :
    (realBridge h).Data (m.params r) (domainParams h r) := by
  let T := realBridge h
  have k : T.rel (m.params r).k (inc (curvature h)) := ⟨curvature h,rfl,fun _ => rfl⟩
  have j : T.rel (m.params r).S (inc (shear h)) := ⟨shear h,rfl,fun _ => rfl⟩
  have a := T.base m.a
  have b := T.base m.b
  have l := T.base m.lam
  refine ⟨k,j,?_,fun e => real_rate h e,a,b,l,T.base _,T.base _,T.base _,
    fun _ => T.base _,fun _ => T.base _,fun _ => T.base _,fun _ => T.base _,fun _ => T.base _,
    m.a_ne,fun s => (m.k_pos r s).ne'⟩
  have k2 := T.mul k k
  have j2 := T.mul j j
  have ratio := T.div a k2 (fun s => mul_ne_zero (m.k_pos r s).ne' (m.k_pos r s).ne')
  have g := T.sub ratio (T.mul k2 (T.add (T.add b (T.mul a j2)) (real_rate h j)))
  have v := T.sub (T.div (T.add g l) T.two (fun _ => two_ne_zero)) ratio
  have eq : (m.params r).τ = fun s =>
      (m.a/((m.params r).k s)^2 - ((m.params r).k s)^2 *
        (m.b+m.a*((m.params r).S s)^2 + m.D (m.params r).S s) + m.lam)/2 -
          m.a/((m.params r).k s)^2 := by
    funext s
    rw [Lead.torsion r h s]
    simp only [Lead.tau,Lead.g,Lead.e,Lead.k,Lead.j,Lead.par,low,first_pair h,J]
    rw [show m.D (m.params r).S s = deriv (S m) s.val from m.D_restrict (S m) s]
    rfl
  rw [eq]
  simp only [domainParams,pow_two]
  exact v

end QSR.Integration.Ord.AxisField
