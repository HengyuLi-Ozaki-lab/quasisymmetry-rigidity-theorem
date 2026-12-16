import Base105
/-! First variations of the second and third jets on the rotating
branch, using only the scaled rows and the original rate of V. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000

theorem jets106 {O : ValuationSubring K} (co : ConstantsIn O)
    {ρ E T V G σ U F L : K} {z g : ResidueField O}
    (s : Seed105 O ρ E T V G σ z g) (b : Base105 O ρ E T V G σ z g)
    (dv : ρ*δ V=F-(1+2*(V-1))*V)
    (p : Reduces O ((V+2*T+U+G)/E) 0)
    (w : Reduces O ((F-L+V*T-U+G*V)/E) (-2)) :
    Reduces O ((U-1)/σ) (-2*z-g) ∧ Reduces O ((F-1)/σ) 0 ∧
    Reduces O ((L+1)/σ) (3*z+2*g) := by
  have one := Reduces.one O
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have u : Reduces O ((U-1)/σ) (-2*z-g) := by
    have q := p.mul b.ee
    rw [← mul_div_assoc,div_mul_cancel₀ _ s.ne,mul_zero] at q
    convert ((q.sub b.sp).sub (two.mul s.sz)).sub s.sg using 1 <;> ring
  have rate : Reduces O (ρ*δ V/σ) 0 := by
    obtain ⟨_,db,_,_⟩ := s.sol
    have q := db.mul b.ee
    rw [← mul_div_assoc,div_mul_cancel₀ _ s.ne,mul_zero,map_add,map_add] at q
    have lead := ((one.add s.rt).add (two.mul (s.rv.sub one))).neg.mul b.sb
    convert ((q.add lead).sub b.dt).sub b.dg using 1 <;> ring
  have f : Reduces O ((F-1)/σ) 0 := by
    rw [dv] at rate
    convert rate.add (b.sp.mul (one.add (two.mul s.rv))) using 1 <;> ring
  refine ⟨u,f,?_⟩
  have q := w.mul b.ee
  rw [← mul_div_assoc,div_mul_cancel₀ _ s.ne,mul_zero] at q
  have vt := (b.sp.mul s.rt).add s.sz
  convert (((f.sub q).add vt).sub u).add (s.sg.mul s.rv) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
