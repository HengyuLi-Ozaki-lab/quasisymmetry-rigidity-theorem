import WaveAU
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAU
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK RawAP


variable {k z Z Z₀ ρ a m r f fp g g₀ : K}
    {Zr u m₀ m₁ f₂ g₁ h₀ ξ : ResidueField O}

theorem remove (co : ConstantsIn O) (ne : η≠0)
    (hk : Reduces O k u) (nu : u≠0) (nz : Zr≠0)
    (hz : Wave2 O η Z Z₀ (-z*ρ*Z₀) Zr (-n*ξ*Zr) (n^2*ξ^2*Zr))
    (hm : Reduces O m m₀)
    (hr : Reduces O ((a/η-m)/η) m₁)
    (hf : Reduces O ((f- -(k*Z₀*m)-η*fp)/η^2) f₂)
    (hg : Reduces O ((g-g₀)/η) g₁)
    (eq : 2*fp+g₀= -2*k*Z₀*(r-z*ρ*m))
    (st : Reduces O ((2*(k*Z*a+η*f)+η^2*g)/η^3) (-h₀/t)) :
    Reduces O ((a/η-m-η*r)/η^2) (-(2*f₂+g₁+h₀/t)/(2*u*Zr)+n*ξ*m₁-n^2*ξ^2*m₀) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa using num O 2
  have nt : (2:ResidueField O) ≠0 := by norm_num
  have sc := (st.sub ((two.mul hf).add hg)).sub
    ((two.mul hk).mul ((hm.mul hz.sec).add (hr.mul hz.first.slope)))
  have nw := mul_ne_zero (mul_ne_zero nt nu) nz
  have nq := (two.mul hk).mul hz.first.base
  have extra : g₀= -2*k*Z₀*(r-z*ρ*m)-2*fp := by linear_combination eq
  convert sc.div nq nw using 1
  · rw [eq_div_iff (nq.nonzero nw),extra]
    field_simp
    ring_nf
    field_simp
    ring
  · rw [eq_div_iff nw,sub_mul,add_mul,div_mul_cancel₀ _ nw]
    ring

end QSR.Integration.Ord.AxisField.Lower.RawAU
