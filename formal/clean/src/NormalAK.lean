import WaveAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


theorem remove {k z z₀ a m f : K} {u v m₀ m₁ : ResidueField O}
    (sr : Reduces O r 0) (nr : r≠0) (ne : η≠0) (sm : Reduces O (η/r) 0)
    (hk : Reduces O k u) (hz : Wave O r z z₀ v (-n*v))
    (hm : Reduces O m m₀) (nu : u≠0) (nv : v≠0)
    (st : (k*z*a+η*f)/η^2∈O)
    (hf : Reduces O ((f- -(k*z₀*m))/r) (-(u*v*(m₁-n*m₀)))) :
    Wave O r (a/η) m m₀ m₁ := by
  have e := (Reduces.self (⟨_,st⟩ : O)).mul sm
  change Reduces O (((k*z*a+η*f)/η^2)*(η/r)) (_*0) at e
  have rew : ((k*z*a+η*f)/η^2)*(η/r)=(k*z*(a/η)+f)/r := by
    rw [sq,←div_div,div_mul_div_cancel₀ ne,add_div,mul_div_cancel_left₀ _ ne,mul_div_assoc]
  rw [rew,mul_zero] at e
  have hc := (e.sub hf).sub ((hk.mul hm).mul hz.slope)
  have nz := mul_ne_zero nu nv
  have sc := hc.div (hk.mul hz.term) nz
  have nk := hk.nonzero nu
  have nx := hz.term.nonzero nv
  have p : Reduces O ((a/η-m)/r) m₁ := by
    convert sc using 1
    · rw [eq_div_iff (mul_ne_zero nk nx)]
      ring
    · rw [eq_div_iff nz]
      ring
  exact Wave.make sr nr hm p

end QSR.Integration.Ord.AxisField.Lower.MixedAK
