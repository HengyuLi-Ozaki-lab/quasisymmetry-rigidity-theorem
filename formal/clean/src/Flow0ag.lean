import Frame0ag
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
structure Flow (h : Ready u m) (O : ValuationSubring K) (f y : ResidueField O) : Prop extends
    Base h O (k h^2) where
  still : Still75 h O (k h^2)
  df : Reduces O (δ (k h^2)) f
  my : Reduces O (mass h) y

theorem of_regular {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (co : ConstantsIn O) (ik : Reduces O (k h) 0)
    (df : Reduces O (δ (k h^2)) f) (my : Reduces O (mass h) y) :
    Flow h O f y := by
  letI : CharZero (ResidueField O) := co.characteristic
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ix : k h^2*X h∈O := by
    have al := as_member (df.div two (by norm_num))
    rw [show k h^2*X h=δ (k h^2)/2 by
      change _=δ (U₀ h)/2;rw [du];unfold U₀;ring]
    exact al
  have eq : k h^2*δ ((k h)⁻¹)/(k h)⁻¹= -(k h^2*X h) := by
    rw [Derivation.leibniz_inv,smul_eq_mul];unfold X;field_simp;ring
  have all := pole_clockW0 gen rank co (inv_mem mk) ((Time0s.small_iff nk).mp ik)
    (show k h^2*δ ((k h)⁻¹)/(k h)⁻¹∈O by rw [eq];exact O.toSubring.neg_mem ix)
  exact ⟨⟨co,ik,all.1,as_member my,ix⟩,all.2,df,my⟩

theorem wind_read {ρ : ℕ → ResidueField O} (z : K) (d : PackT.Data)
    (co : ConstantsIn O) (still : Still75 h O e) (me : e∈intrinsic h) (ne : e≠0)
    (mz : z∈intrinsic h) (dE : Reduces O (δ e) (ρ 6)) (m0 : Image O ρ (e*z) d)
    (j : ℕ) : Image O ρ (e^(j+1)*δ^[j] z) (wind d j) := by
  have zz (i : ℕ) : δ^[i] z∈intrinsic h := by
    induction i with
    | zero => exact mz
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact intrinsic_stable h _ ih
  induction j with
  | zero => rw [zero_add,pow_one,Function.iterate_zero_apply];exact m0
  | succ j ih =>
    obtain ⟨v,rv,cv⟩ := ih
    have nat : Reduces O ((j+1:ℕ):K) ((j+1:ℕ):ResidueField O) := by
      simpa only [map_natCast] using co.specialize ((j+1:ℕ):ℂ)
    have dg : Reduces O (e*δ (e^(j+1))/e^(j+1)) (-(-(((j+1:ℕ):ResidueField O)*ρ 6))) := by
      rw [neg_neg]
      convert nat.mul dE using 1
      rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ]
      field_simp;ring
    rw [Function.iterate_succ_apply',pow_succ e (j+1)]
    exact ⟨_,jetW1i h still (pow_mem me _) (pow_ne_zero _ ne) (zz j) dg rv,
      ((Correct.lit ρ (j+1)).mul (Correct.atom ρ 6)).neg.mul cv⟩

theorem Flow.spin_read (g : Flow h O f y) :
    Reduces O (k h^2*torque h) ((f*y-y^2-putConstant g.co (m.a:ℂ)^2)/
      (2*putConstant g.co (m.a:ℂ))) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : realInclusion m.a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have nz : putConstant g.co (m.a:ℂ) ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ra : Reduces O (realInclusion m.a) (putConstant g.co (m.a:ℂ)) := g.co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have low : q68 h ∈ O := O.toSubring.mul_mem (g.co _) (g.co _)
  have small : Reduces O (k h^2) 0 := by simpa only [zero_pow (by decide : 2≠0)] using g.hk.pow 2
  have e₁ := smulW1f small (O.toSubring.mul_mem (show realInclusion m.a∈O from g.co _)
    (show realInclusion m.lam∈O from g.co _))
  have e₂ := smulW1f small (O.toSubring.mul_mem (as_member small) low)
  have e₃ := g.still _ (Time0s.mass_mem h) (as_member g.my)
  have val := ((((((g.df.mul g.my).sub (g.my.pow 2)).sub (ra.pow 2)).add e₁).sub e₂).sub e₃).div
    (two.mul ra) (mul_ne_zero (by norm_num) nz)
  rw [add_zero,sub_zero,sub_zero] at val
  convert val using 1
  have l : δ (W h)+q68 h+W h^2=
      realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
      2*(realInclusion m.a*torque h/k h^2) := shear_law h
  rw [Time0t.dm,show δ (k h^2)=2*X h*k h^2 from du h]
  unfold mass U₀
  field_simp at l ⊢
  apply mul_right_cancel₀ (pow_ne_zero 4 nk)
  linear_combination l

end QSR.Integration.Ord.AxisField.Lower.Cone0ag
