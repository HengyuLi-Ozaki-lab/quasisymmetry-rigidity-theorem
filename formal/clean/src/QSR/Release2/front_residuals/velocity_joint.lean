import QSR.Release2.front_coordinates.cartesian_rows_estimates

/-! Parameter-dependent angular Green inversion for the reconstructed physical velocity. -/
noncomputable section
namespace QSR.FrontVelocity
open QSR.ProjectedTransport QSR.FrontPeriodic QSR.CircleInverse Function Filter Set
open scoped Topology ContDiff
set_option maxHeartbeats 1400000
open private smooth_integral from QSR.Release2.circle_front_linear.circle_inverse

private theorem labelsSmooth : ContDiff ℝ ∞ labels :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)

private theorem jointScale {k : ℝ→ℝ→ℝ} (sk : ContDiff ℝ ∞ (uncurry k)) {f : ℝ→Loop 1}
    (sf : Joint (fun l => (f l).val)) (hs : ∀ l, ContDiff ℝ ∞ (k l)) :
    Joint (fun l => (Loop.scale (k l) (hs l) (f l)).val) := (sk.comp labelsSmooth).mul sf

private theorem jointProj {f : ℝ→Loop 1} (sf : Joint (fun l => (f l).val)) :
    Joint (fun l => (f l).proj.val) := sf.sub ((Joint.mean sf).comp labelsSmooth)

private theorem smoothConvolution {k v : Three→ℝ} (sk : ContDiff ℝ ∞ k) (sv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun q : Three => ∫ t in (0:ℝ)..1,k (q.1,q.2.1,t)*v (q.1,q.2.1,q.2.2+t)) := by
  let L := fun z : Three×ℝ => (z.1.1,z.1.2.1,z.2)
  let R := fun z : Three×ℝ => (z.1.1,z.1.2.1,z.1.2.2+z.2)
  have sL : ContDiff ℝ ∞ L := by dsimp [L]; fun_prop
  have sR : ContDiff ℝ ∞ R := by dsimp [R]; fun_prop
  exact smooth_integral ((sk.comp sL).mul (sv.comp sR)) 1

/-- Smoothness in both physical labels of the actual angular inverse, uniformly
through zero and flat drift profiles. -/
theorem jointGreen {a b : ℝ→ℝ→ℝ} (sa : ContDiff ℝ ∞ (uncurry a)) (sb : ContDiff ℝ ∞ (uncurry b))
    {f : ℝ→Loop 1} (sf : Joint (fun l => (f l).val)) (an : ∀ l r, a l r≠0)
    (sa₁ : ∀ l,ContDiff ℝ ∞ (a l)) (sb₁ : ∀ l,ContDiff ℝ ∞ (b l)) :
    Joint (fun l => (Loop.green zero_lt_one (a l) (b l) (sa₁ l) (sb₁ l) (an l) (f l)).val) := by
  let kernel := fun q : Three => weight (b q.1 q.2.1) q.2.2
  have sk : ContDiff ℝ ∞ kernel := weight_smooth.comp (f:=fun q : Three => (b q.1 q.2.1,q.2.2))
    ((sb.comp labelsSmooth).prodMk (contDiff_snd.comp contDiff_snd))
  have wT : ContDiff ℝ ∞ (fun q : Three => weight (b q.1 q.2.1) 1) := weight_smooth.comp
    (f:=fun q : Three => (b q.1 q.2.1,(1:ℝ))) ((sb.comp labelsSmooth).prodMk contDiff_const)
  have den : ContDiff ℝ ∞ (fun q : Three => a q.1 q.2.1*weight (b q.1 q.2.1) 1) :=
    (sa.comp labelsSmooth).mul wT
  exact (smoothConvolution (k:=kernel) (v:=uncurry fun l => (f l).val) sk sf).div den
    (fun z => mul_ne_zero (an z.1 z.2.1) (weight_positive (b z.1 z.2.1) zero_lt_one).ne')

theorem joint_velocity {d : ℝ→Data 1} (jd : JointData d) :
    Joint (fun l => ((d l).vel zero_lt_one).val) := by
  let b := fun l r => deriv (d l).C r / (d l).a r
  have an := fun l => (d l).an
  have dc := joint_scalar_deriv jd.C
  have hC l := (contDiff_infty_iff_deriv.mp (d l).sc).2
  have sb : ContDiff ℝ ∞ (uncurry b) := dc.div jd.a (fun w => an w.1 w.2)
  have sb₁ (l) : ContDiff ℝ ∞ (b l) := (hC l).div (d l).sa (an l)
  have bs : Joint (fun l => (d l).bs.val) := jointScale jd.b jd.s (fun l => (d l).sb)
  have eta : Joint (fun l => (d l).eta.val) := jd.delta.add bs
  have h₀ : Joint (fun l => (d l).H₀.val) := ((jointScale jd.C jd.transverseU (fun l => (d l).sc)).sub jd.innerU).sub
    (jointScale dc bs hC)
  have G : Joint (fun l => ((d l).G zero_lt_one).val) :=
    jointGreen jd.a sb (jointProj h₀) an (fun l => (d l).sa) sb₁
  have n : Joint (fun l => ((d l).n zero_lt_one).val) := (jointProj eta).sub G
  have force : Joint (fun l => ((d l).F zero_lt_one).val) := (jointProj (Joint.loop_dr bs)).sub (Joint.loop_dr G)
  have amp : Joint (fun l => ((d l).amp zero_lt_one).val) :=
    jointGreen jd.a sb (f:=fun l => ((d l).F zero_lt_one).sub ((d l).n zero_lt_one).dr)
      (force.sub (Joint.loop_dr n)) an (fun l => (d l).sa) sb₁
  exact (jointScale jd.a (Joint.angle amp) (fun l => (d l).sa)).sub force

theorem actual_full_circle {T : ℝ} (d : Data T) (hp : 0<T) :
    (d.vel hp).val=QSR.FullCircle.velocity T d.a d.C (d.n hp).val (d.F hp).val := rfl

#print axioms actual_full_circle
#print axioms jointGreen
#print axioms joint_velocity
end QSR.FrontVelocity
