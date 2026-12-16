import FinishGu
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGw
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT HarmonicGt
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 150000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m}
open FastGe Bound0y HarmonicGu
variable {r : Remaining}

theorem four_zero (x : K) (tr : Transcendental ℂ x) (N B D L kap T J Kc : ℝ)
    (eq : HarmonicGu.exterior (realInclusion N) (realInclusion B) (realInclusion D) (realInclusion L)
          (realInclusion kap) (realInclusion T) (realInclusion J) (realInclusion Kc) x=0) :
    ex0 N B D L kap T J Kc=0 ∧ ex1 N B D L kap T J Kc=0 ∧ ex2 N B D L kap T J Kc=0 ∧ ex3 N B D L kap T J Kc=0 := by
  refine (fun q => ⟨q.1,q.2.1,q.2.2.1,q.2.2.2.1⟩) (HarmonicGt.coefficients x tr
    (ex0 N B D L kap T J Kc) (ex1 N B D L kap T J Kc) (ex2 N B D L kap T J Kc)
    (ex3 N B D L kap T J Kc) (ex4 N B D L kap T J Kc) 0 ?_)
  simpa only [HarmonicGu.exterior,ex0,ex1,ex2,ex3,ex4,map_mul,map_neg,map_add,map_sub,map_div₀,map_pow,
    map_zero,map_one,map_ofNat,mul_zero,add_zero] using eq

theorem readFour {N κ β η T J : ℝ} {x σ : K}
    (a : HarmonicGt.Orbit h N κ β η T J x σ)
    (rows : FieldRows h r) (hq : r.p₂ 1=0) :
    ex0 N (tbB m r) (diff m r) (m.b*m.lam) κ T J (m.b*r.K₀)=0 ∧
    ex1 N (tbB m r) (diff m r) (m.b*m.lam) κ T J (m.b*r.K₀)=0 ∧
    ex2 N (tbB m r) (diff m r) (m.b*m.lam) κ T J (m.b*r.K₀)=0 ∧
    ex3 N (tbB m r) (diff m r) (m.b*m.lam) κ T J (m.b*r.K₀)=0 := by
  have c := rates a
  have vanish0 := vanish c rows hq
  have eq : realInclusion (m.a*m.b^3) =
      realInclusion κ^2 * realInclusion T * (realInclusion T - 1) * realInclusion J^2 / 4 := by
    have v : m.a*m.b^3=κ^2*T*(T-1)*J^2/4 := by linear_combination a.lab/4
    rw [v]
    simp only [map_div₀,map_ofNat,map_mul,map_pow,map_sub,map_one]
  rw [eq, collapse] at vanish0
  exact four_zero x a.tr N (tbB m r) (diff m r) (m.b*m.lam) κ T J (m.b*r.K₀)
    ((mul_eq_zero.mp vanish0).resolve_left (pow_ne_zero 3 (nonzero_v c)))

end QSR.Integration.Ord.AxisField.Lower.HarmonicGw
