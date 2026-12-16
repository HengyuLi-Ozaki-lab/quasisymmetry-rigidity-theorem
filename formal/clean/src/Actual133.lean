import Jets133
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
theorem substitution133 {O : ValuationSubring K} {co : ConstantsIn O}
    {v b d : ResidueField O} {η : K} {i : ℂ}
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
      (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
    let ξ := extend133 h r σ
    ∀ j, (L133 j).eval ξ=t133.eval ξ^hd133 j*actual132 h r j := by
  intro a A Z J ρ E T V U F L G σ ξ
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨sq,_,_,_,nd,_,_,_,_,_,nZ,nJ,_,_,_,rate,_⟩ := id chart
  obtain ⟨_,jj,clock,_⟩ := chart130 h r chart
  have ng : G ≠ 0 := (rates130 h r chart).1
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have nz : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  change Z ≠ 0 at nZ
  change J ≠ 0 at nJ
  have ri : ξ 0 ^ 2 = -1 := by
    change (algebraMap ℂ K i)^2 = -1
    rw [← map_pow,sq,map_neg,map_one]
  have zz : ad133.eval ξ * Z = 1 := by
    change A * (1/(A*Z)) * Z = 1
    field_simp
  have je : j133.eval ξ = J := by
    change a*a*(E/G^2)*G*(1/(A*Z))=J
    rw [← pow_two]
    exact jj.symm
  have rh : rho133.eval ξ = ρ := by
    change ((2:ℤ):K)*a*(A*(1/(A*Z)))*(E/G^2)*(G*G)=ρ
    rw [Int.cast_ofNat,← pow_two,← mul_assoc (2*a)]
    exact clock.symm
  have p := jets133 h r (i:=i) 0 (by decide) (.lit 1) (.lit 1) ri rfl zz je
    (by change _=((1:ℤ):K)*Z;rw [pow_zero,Int.cast_one];rfl)
    (by change _=((1:ℤ):K)*J;rw [pow_zero,Int.cast_one];rfl)
  have q := jets133 h r (i:=i) 1 (by decide) (.lit 1) (.mul (.atom 1) (.atom 12)) ri rfl zz je
    (by change _^1*δ Z=((1:ℤ):K)*Z
        rw [rh,pow_one,Int.cast_one,one_mul]
        exact div_mul_cancel₀ _ nz)
    (by change _^1*δ J=G*(T/G)*J
        rw [rh,pow_one,mul_div_cancel₀ _ ng]
        exact (div_mul_cancel₀ _ nJ).symm)
  have t := jets133 h r (i:=i) 2 (by decide) (.mul (.atom 1) (.atom 14))
    (.mul (.atom 1) (.atom 15)) ri rfl zz je
    (by change _^2*δ^[2] Z=G*(V/G)*Z
        rw [rh,mul_div_cancel₀ _ ng]
        exact (div_mul_cancel₀ _ nZ).symm)
    (by change _^2*δ^[2] J=G*(U/G)*J
        rw [rh,mul_div_cancel₀ _ ng]
        exact (div_mul_cancel₀ _ nJ).symm)
  have v₁ := jets133 h r (i:=i) 3 (by decide) (.mul (.atom 1) (.atom 16))
    (.mul (.atom 1) (.atom 17)) ri rfl zz je
    (by change _^3*δ^[3] Z=G*(F/G)*Z
        rw [rh,mul_div_cancel₀ _ ng]
        exact (div_mul_cancel₀ _ nZ).symm)
    (by change _^3*δ^[3] J=G*(L/G)*J
        rw [rh,mul_div_cancel₀ _ ng]
        exact (div_mul_cancel₀ _ nJ).symm)
  intro j
  by_cases le : j < 18
  · rw [show hd133 j = 0 by unfold hd133;rw [if_neg (by omega)],pow_zero,one_mul]
    interval_cases j
    · change ((0:ℤ):K) = ((0:ℕ):K); simp
    · change ((0:ℤ):K) = ((0:ℕ):K); simp
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change ((0:ℤ):K) = ((0:ℕ):K); simp
    · exact (readS74 h r).2.2.1.symm
    · change ((0:ℤ):K) = ((0:ℕ):K); simp
    · change ((0:ℤ):K) = ((0:ℕ):K); simp
    · change ((0:ℤ):K) = ((0:ℕ):K); simp
    · change ((0:ℤ):K) = ((0:ℕ):K); simp
    · change ((0:ℤ):K) = ((0:ℕ):K); simp
    · change ((0:ℤ):K) = ((0:ℕ):K); simp
  by_cases hi : j ≤ 25
  · rw [show hd133 j = 1 by unfold hd133;rw [if_pos (by omega)],pow_one]
    interval_cases j
    · exact p.1
    · exact p.2
    · exact q.1
    · exact q.2
    · exact t.1
    · exact t.2
    · exact v₁.1
    · exact v₁.2
  · have e : L133 j = .atom j := by
      unfold L133
      repeat rw [if_neg (by omega)]
    rw [e,show hd133 j = 0 by unfold hd133;rw [if_neg (by omega)],pow_zero,one_mul]
    change extend133 h r σ j=_
    exact if_neg (by omega : ¬j < 26)

end QSR.Integration.Ord.AxisField.Lower

