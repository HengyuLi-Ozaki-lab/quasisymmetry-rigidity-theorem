import Flow0ag
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Cone0ag
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac EndW0r Time0t
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e V Z : K} {ν : ℚ}

variable {f y : ResidueField O}
theorem Flow.physical (g : Flow h O f y) (r : Remaining) :
    Normal O (k h) (symbolW0q h r) (putConstant g.co (m.a:ℂ)) f y := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ne := pow_ne_zero 2 nk
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have me : k h^2∈intrinsic h := pow_mem mk _
  have small : Reduces O (k h^2) 0 := by simpa only [zero_pow (by decide : 2≠0)] using g.hk.pow 2
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  let a := putConstant g.co (m.a:ℂ)
  let ρ := vars a f y
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nb : basis ρ ≠ 0 := mul_ne_zero one_ne_zero na
  have fr : Frame O (k h) (k h^2) (k h) sWeight tWeight uWeight (symbolW0q h r) := by
    rw [←unslot]
    refine frame r g.toBase g.hk small g.hk nk ne nk ?_ ?_ g.hw ?_ (torsion_mem h)
    · rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
    · rw [zpow_zero,zpow_one,one_mul,mul_one]
    · rw [zpow_zero,zpow_one,one_mul,mul_one]
      exact as_member g.spin_read
  have one : Correct ρ 1 (.lit 1) := by simpa only [Nat.cast_one] using Correct.lit ρ 1
  refine ⟨fr,nb,⟨1,by rw [div_self ne];exact Reduces.one O,one⟩,?_⟩
  intro j hj
  by_cases h0 : j=0
  · subst j
    change Image O ρ (k h^(-1:ℤ)*(k h^2)^(0:ℤ)*k h^(0:ℤ)*k h) (.lit 1)
    rw [zpow_neg_one,zpow_zero,zpow_zero,mul_one,mul_one,inv_mul_cancel₀ nk]
    exact ⟨1,Reduces.one O,one⟩
  by_cases h2 : j=2
  · subst j
    change Image O ρ (k h^(0:ℤ)*(k h^2)^(0:ℤ)*k h^(0:ℤ)*realInclusion m.a) (.atom 2)
    rw [zpow_zero,zpow_zero,one_mul,one_mul,one_mul]
    exact ⟨a,g.co.specialize _,Correct.atom ρ 2⟩
  by_cases h41 : j=41
  · subst j
    change Image O ρ (k h^(0:ℤ)*(k h^2)^(1:ℤ)*k h^(0:ℤ)*W h) (.atom 7)
    rw [zpow_zero,zpow_one,one_mul,mul_one]
    exact ⟨y,g.my,Correct.atom ρ 7⟩
  by_cases h42 : j<42
  · refine ⟨_,Reduces.self (⟨_,fr.bounds j hj⟩:O),?_⟩
    simp only [chart,if_neg h0,if_neg h2,if_neg h41,if_pos h42]
    intro bad
    contradiction
  change Image O ρ _ (chart j)
  simp only [chart,if_neg h0,if_neg h2,if_neg h41,if_neg h42,
    sWeight,tWeight,uWeight,wt,if_neg (show ¬j<41 by omega),symbolW0q,
    if_pos hj,zero_mul,zero_add,one_mul,zpow_zero,mul_one]
  by_cases lt : j<52
  · simp only [if_pos lt,zpow_zero,one_mul,mul_one]
    rw [show j-41=j-42+1 by omega,zpow_natCast]
    apply wind_read (ρ:=ρ) _ _ g.co g.still me ne (ShearGc.xmem h) g.df
    have rx : Reduces O (k h^2*X h) (f/2) := by
      rw [show k h^2*X h=δ (k h^2)/2 by
        change _=δ (U₀ h)/2;rw [du];unfold U₀;ring]
      exact g.df.div two (by norm_num)
    refine ⟨f/2,rx,?_⟩
    have z := eval_spec ρ nb (.div (.atom 6) (.lit 2))
    change Correct ρ (f/((2:ℕ):ResidueField O)) _ at z
    rw [Nat.cast_ofNat] at z
    exact z
  simp only [if_neg lt,zpow_zero,one_mul,mul_one]
  rw [add_comm (1:ℤ),←Int.natCast_succ,zpow_natCast]
  apply wind_read (ρ:=ρ) _ _ g.co g.still me ne (torsion_mem h) g.df
  refine ⟨_,g.spin_read,?_⟩
  have z := eval_spec ρ nb spin
  change Correct ρ ((f*y-y^2-a^2)/(((2:ℕ):ResidueField O)*a)) _ at z
  rw [Nat.cast_ofNat] at z
  exact z

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
