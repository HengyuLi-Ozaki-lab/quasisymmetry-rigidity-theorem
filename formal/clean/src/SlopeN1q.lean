import FinalN1p
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {e t z : K}
theorem rateN1q (g : MovingW0j h O e 1) {y : ResidueField O}
    (mt : t∈intrinsic h) (nt : t≠0) (mz : z∈intrinsic h)
    (dt : Reduces O (e*δ t/t) y) (dz : Reduces O (e*δ z/z) y) : z/t∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_contra bad
  have nz : z≠0 := by intro l;rw [l,zero_div] at bad;exact bad O.zero_mem
  obtain ⟨c,eq,_,sx⟩ := pole_inverse bad
  have st : Reduces O (t/z) 0 := by
    rw [←inv_div]
    exact ⟨c,eq_inv_of_mul_eq_one_left eq,sx⟩
  have a := dt.sub dz
  rw [sub_self,show e*δ t/t-e*δ z/z=e*δ (t/z)/(t/z) by
    simp only [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring] at a
  exact nonzeroIW1i (g.strict _ (div_mem mt mz) (div_ne_zero nt nz) st _ a) (neg_zero)

theorem ratesN1q (g : MovingW0j h O e 1) :
    Reduces O (e*δ e/e) (-1) ∧ Reduces O (e*δ (e^2)/e^2) (-2) := by
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  constructor
  · rw [mul_div_cancel_left₀ _ g.ne]; exact g.de
  · have a := two.mul g.de
    rw [mul_neg,mul_one] at a
    convert a using 1
    rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
    norm_num
    have ne := g.ne
    field_simp
    ring

theorem scaledN1q (g : MovingW0j h O e 1) (mz : z∈intrinsic h)
    (nz : z≠0) {y : ResidueField O} (dz : Reduces O (e*δ z/z) y)
    {v : K} (mv : v∈intrinsic h) {d : ResidueField O} (rd : Reduces O (v/z) d) :
    Reduces O (e*δ v/z) (y*d) := by
  rw [div_eq_inv_mul] at rd
  have j := jetW1i h g.still (inv_mem mz) (inv_ne_zero nz) mv (logInvW1jS nz dz) rd
  rwa [div_eq_inv_mul,←mul_assoc]

end QSR.Integration.Ord.AxisField.Lower
