import Data110
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {ρ E T V U F L G N σ : K} {e t g : ResidueField O}

theorem jets110 (co : ConstantsIn O) (s : Seed110 O ρ E T V U F L G σ e t g) :
    Jets110 O ρ E T V U F L G σ e t g := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have one := Reduces.one O
  obtain ⟨dt,_,dg,pm⟩ := s.sol
  have rp := s.rv.sub one
  have np : (0:ResidueField O)-1 ≠ 0 := by norm_num
  have q := pm.div rp np
  rw [mul_div_assoc (V-1),mul_div_cancel_left₀ _ (rp.nonzero np)] at q
  have m : Reduces O ((2*(V+T+G)+G*T+2*T*(T+1))/E) 1 := by
    convert q using 1
    norm_num
  have m₁ := m.mul s.se
  rw [div_mul_div_cancel₀ s.ne] at m₁
  have sv : Reduces O (V/σ) (e-2*t-g) := by
    have a := ((m₁.sub (s.rg.mul s.st)).sub ((two.mul s.st).mul (s.rt.add one))).div two two_ne_zero
    convert (a.sub s.st).sub s.sg using 1 <;> ring
  have p := s.p.mul s.se
  rw [div_mul_div_cancel₀ s.ne] at p
  have su : Reduces O (U/σ) e := by
    convert ((p.sub sv).sub (two.mul s.st)).sub s.sg using 1 <;> ring
  have u : Reduces O U 0 := by
    have a := s.p.mul s.re
    rw [div_mul_cancel₀ _ s.ne] at a
    convert ((a.sub s.rv).sub (two.mul s.rt)).sub s.rg using 1 <;> ring
  have h := s.h.mul s.se
  have f := s.f.mul s.se
  rw [div_mul_div_cancel₀ s.ne] at h f
  have sf : Reduces O (F/σ) (-e) := by
    have a := ((((h.add f).sub (sv.mul s.rt)).add su).sub (s.rg.mul sv)).sub
      ((two.mul sv).mul u)
    have b := a.div (one.add s.rt) (by norm_num)
    convert b using 1
    · rw [show (F-L+V*T-U+G*V)/σ+(T*F+2*V*U+L)/σ - V/σ*T + U/σ - G*(V/σ) -
            2*(V/σ)*U=(1+T)*(F/σ) by ring]
      rw [mul_div_cancel_left₀ _ ((one.add s.rt).nonzero (by norm_num))]
    · ring
  have sl : Reduces O (L/σ) 0 := by
    convert (f.sub (s.rt.mul sf)).sub ((two.mul sv).mul u) using 1 <;> ring
  have d1 := dt.mul s.se
  have d2 := dg.mul s.se
  rw [div_mul_div_cancel₀ s.ne] at d1 d2
  refine ⟨m,u,sv,su,sf,sl,?_,?_,?_⟩
  · convert (d1.sub ((one.add s.rt).mul ((sv.add s.st).add s.sg))).add (s.st.mul s.rg)
      using 1 <;> ring
  · convert d2.sub ((rp.add s.rt).mul s.sg) using 1 <;> ring
  · rw [s.rate]
    convert (one.sub rp).mul s.se using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

