import NormEarlyW0l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

structure PeakDataW0l (h : Ready u m) (O : ValuationSubring K) (η : K)
    (R : ResidueField O) : Prop extends ClockW0j h O η R where
  bw : Reduces O (η*W h) (-R)
  sk : Reduces O (η*k h) 0
  mv : η*V76 h∈O

theorem dataW0l (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (bd : OrderW0k h O) (out : W h∉O) (bad : X h/k h∉O) : PeakDataW0l h O η R := by
  obtain ⟨w,eq,_,red⟩ := pole_inverse bad
  have small : Reduces O (η*k h) 0 := by
    refine ⟨w,?_ ,red⟩
    rw [eq_inv_of_mul_eq_one_left eq,inv_div,div_eq_inv_mul,eq_inv_of_mul_eq_one_left g.one]
  exact ⟨g,(poleW0j r rows g out).1,small,bd _ g.ne (as_member small)
    (by rw [g.one];exact O.one_mem)⟩

theorem earlyW0l (r : Remaining) (rows : FieldRows h r) (g : PeakDataW0l h O η R) :
    ∃ z, Reduces O (η*V76 h) z ∧ z^2= -4*(putConstant g.co (m.a:ℂ))^2*(R+1)^2 := by
  have co := g.co
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨z,dZ⟩ : ∃ z, Reduces O (η*V76 h) z := ⟨_,Reduces.self (⟨_,g.mv⟩:O)⟩
  have da : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have dB := g.bw
  have dX : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  obtain ⟨dE,dF⟩ := xjetsW1i h g.still g.me g.ne g.one g.de
  have dp : Reduces O (η*δ η/η) (-R) := by rw [mul_div_cancel_left₀ _ g.ne];exact g.de
  obtain ⟨dM,dJ⟩ := jet2W1i h g.still g.me g.ne g.me g.ne vmemW1i g.de dp dZ
  rw [←sq] at dM
  rw [←pow_succ'] at dJ
  have cq : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have re (v : ℝ) : realInclusion v∈O := co (v:ℂ)
  have m₁ := smulW1f g.te (memearly0W0l (re m.a) cq (re m.lam) (re r.K₀)
    (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (as_member g.st) (as_member g.te)
    (as_member g.sk) (as_member dB) (as_member dX) (as_member dE)
    (as_member dZ) (as_member dM) (as_member dJ))
  have m₂ := smulW1f g.sk (memearly1W0l (re m.a) cq (re m.lam)
    (re (r.p₂ 0)) (re (r.p₂ 2)) (as_member g.sk) (as_member dB) (as_member dX) (as_member dE))
  have van := normEarlyW0l (realInclusion m.a) (q68 h) (realInclusion m.lam) (W h)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (k h) (k h)⁻¹ (X h) (δ (X h)) (δ (δ (X h))) (V76 h) (δ (V76 h)) (δ (δ (V76 h))) η
  rw [exactW1i h r rows,mul_zero] at van
  have c2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have c4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have c8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have c10 : Reduces O 10 10 := by simpa only [map_ofNat] using co.specialize (10:ℂ)
  have c16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have c32 : Reduces O 32 32 := by simpa only [map_ofNat] using co.specialize (32:ℂ)
  have c56 : Reduces O 56 56 := by simpa only [map_ofNat] using co.specialize (56:ℂ)
  have c64 : Reduces O 64 64 := by simpa only [map_ofNat] using co.specialize (64:ℂ)
  have c72 : Reduces O 72 72 := by simpa only [map_ofNat] using co.specialize (72:ℂ)
  have face := (((((((((((((((((c64.mul (dB.pow 3)).mul dX).mul (da.pow 2)).sub (((c8.mul (dB.pow 2)).mul dE).mul (da.pow 2))).sub (((c56.mul (dB.pow 2)).mul (dX.pow 2)).mul (da.pow 2))).sub ((c2.mul (dB.pow 2)).mul (dZ.pow 2))).add ((((c72.mul dB).mul dE).mul dX).mul (da.pow 2))).sub (((c16.mul dB).mul dF).mul (da.pow 2))).add (((c10.mul dB).mul dM).mul dZ)).add (((c8.mul dB).mul (dX.pow 3)).mul (da.pow 2))).add (((c2.mul dB).mul dX).mul (dZ.pow 2))).add ((c16.mul (dE.pow 2)).mul (da.pow 2))).sub (((c32.mul dE).mul (dX.pow 2)).mul (da.pow 2))).add (((c16.mul dF).mul dX).mul (da.pow 2))).add ((c4.mul dJ).mul dZ)).add (c4.mul (dM.pow 2))).sub (((c8.mul dM).mul dX).mul dZ))

  have val := (face.add m₁).add m₂
  rw [←van] at val
  refine ⟨z,dZ,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-10:ResidueField O)≠0) (nonzeroIW1i g.pos))
  linear_combination val.unique (Reduces.zero O)

end QSR.Integration.Ord.AxisField.Lower
