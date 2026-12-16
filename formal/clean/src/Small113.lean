import Assembly112
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {E T G V ρ σ : K} {t g : ResidueField O}

/-- All products of two controlled factors vanish after division by E. -/
theorem prod113 {X Y : K} {x y : ResidueField O} (ns : σ ≠ 0)
    (tiny : Reduces O (σ^2/E) 0) (rx : Reduces O (X/σ) x) (ry : Reduces O (Y/σ) y) :
    Reduces O (X*Y/E) 0 := by
  have a := (rx.mul ry).mul tiny
  rw [mul_zero] at a
  convert a using 1
  rw [div_mul_div_comm,← pow_two,div_mul_div_cancel₀ (pow_ne_zero 2 ns)]

theorem small113 (co : ConstantsIn O)
    (ns : σ ≠ 0) (tiny : Reduces O (σ^2/E) 0)
    (st : Reduces O (T/σ) t) (sg : Reduces O (G/σ) g)
    (rv : Reduces O V 0) (rt : Reduces O T 0) (rg : Reduces O G 0)
    (sol : Solved102 O ρ E T V G 0 0 0) :
    Reduces O ((2*(ρ*δ T-T))/E) 1 ∧ Reduces O ((ρ*δ G-G)/E) 0 ∧ Reduces O (V*G/E) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨dt,_,dg,pm⟩ := sol
  have rp := rv.sub (Reduces.one O)
  have np : (0:ResidueField O)-1 ≠ 0 := by norm_num
  have q := pm.div rp np
  rw [mul_div_assoc (V-1),mul_div_cancel_left₀ _ (rp.nonzero np)] at q
  have m : Reduces O ((2*(V+T+G)+G*T+2*T*(T+1))/E) 1 := by
    convert q using 1
    norm_num
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have a := prod113 ns tiny sg st
  have b := prod113 ns tiny st st
  have u : Reduces O ((V+2*T+G)/E) (1/2) := by
    convert ((m.sub a).sub (two.mul b)).div two two_ne_zero using 1 <;> ring
  have tv := ((u.mul rt).sub (two.mul b)).sub a
  have gv := ((u.mul rg).sub (two.mul a)).sub (prod113 ns tiny sg sg)
  constructor
  · convert two.mul (((dt.sub u).sub tv).sub b) using 1 <;> ring
  · constructor
    · convert (dg.sub gv).sub a using 1 <;> ring
    · convert gv using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

