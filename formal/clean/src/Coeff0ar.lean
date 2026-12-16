import CoreGt
import DefsGu
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.HarmonicGu
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
attribute [local instance] czW1f

theorem exterior_zero (x : K) (tr : Transcendental ℂ x) (N B D L kap T J Kc : ℝ)
    (eq : exterior (realInclusion N) (realInclusion B) (realInclusion D) (realInclusion L)
          (realInclusion kap) (realInclusion T) (realInclusion J) (realInclusion Kc) x=0) :
    ex0 N B D L kap T J Kc=0 ∧ ex1 N B D L kap T J Kc=0 ∧ ex2 N B D L kap T J Kc=0 := by
  refine (fun q => ⟨q.1,q.2.1,q.2.2.1⟩) (HarmonicGt.coefficients x tr
    (ex0 N B D L kap T J Kc) (ex1 N B D L kap T J Kc) (ex2 N B D L kap T J Kc)
    (ex3 N B D L kap T J Kc) (ex4 N B D L kap T J Kc) 0 ?_)
  simpa only [exterior,ex0,ex1,ex2,ex3,ex4,map_mul,map_neg,map_add,map_sub,map_div₀,map_pow,
    map_zero,map_one,map_ofNat,mul_zero,add_zero] using eq

end QSR.Integration.Ord.AxisField.Lower.HarmonicGu
