import Data105
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {ρ E T V G σ Y C q : K} {z g d : ResidueField O}

theorem direction105 (ng : G ≠ 0) (rt : Reduces O T (-1)) (rg : Reduces O G 0) :
    ∃ (σ : K) (z g : ResidueField O), σ ≠ 0 ∧ Reduces O σ 0 ∧
      Reduces O ((T+1)/σ) z ∧ Reduces O (G/σ) g ∧ (z=1 ∨ g=1) := by
  by_cases m : (T+1)/G ∈ O
  · exact ⟨G,_,1,ng,rg,Reduces.self (⟨_,m⟩:O),by rw [div_self ng]; exact Reduces.one O,.inr rfl⟩
  have n : T+1 ≠ 0 := by
    intro e
    apply m
    rw [e,zero_div]
    exact O.zero_mem
  have mg := (O.mem_or_inv_mem _).resolve_left m
  rw [inv_div] at mg
  exact ⟨T+1,1,_,n,by simpa only [neg_add_cancel] using rt.add (Reduces.one O),
    by rw [div_self n]; exact Reduces.one O,Reduces.self (⟨_,mg⟩:O),.inl rfl⟩

theorem rate105 (tan : Tangent69 h O η) (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    {w : K} (mw : w ∈ intrinsic h) (sw : Reduces O (w/σ) 0) :
    Reduces O (ρ*δ w/σ) 0 := by
  rw [div_eq_inv_mul] at sw
  have t := (Rate73.small tan mw sw).div scale nd
  rw [zero_div,div_div_eq_mul_div,mul_right_comm σ⁻¹ η,
    mul_right_comm _ η ρ,mul_div_cancel_right₀ _ tan.ne] at t
  convert t using 1
  ring

/-- At the I centre, one first-order expansion suffices. No relative
order of the freely transported correction C and σ is needed. -/
theorem turn105 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mt : T ∈ intrinsic h) (mg : G ∈ intrinsic h)
    (my : Y ∈ intrinsic h) (mq : q ∈ intrinsic h) (mc : C ∈ intrinsic h)
    (sz : Reduces O ((T+1)/σ) z) (sg : Reduces O (G/σ) g) (unit : z=1 ∨ g=1)
    (dt : Reduces O (ρ*δ T/σ) (-g)) (dg : Reduces O (ρ*δ G/σ) g)
    (dy : Reduces O ((ρ*δ Y+Y-q)/σ) (-6*z-3*g))
    (dq : Reduces O (ρ*δ q/σ) (-3*z-2*g))
    (dc : Reduces O ((ρ*δ C+C)/σ) 0)
    (exp : Reduces O ((Y-1-C)/σ) (-2*z-2*g)) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have c1 : δ (1:K)=0 := by simpa only [Nat.cast_one] using δ.map_natCast 1
  have c2 : δ (2:K)=0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 2
  have c3 : δ (3:K)=0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 3
  have c4 : δ (4:K)=0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 4
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have r3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have r4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have mz := add_mem mt (one_mem _)
  have m2 : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have m3 : (3:K) ∈ intrinsic h := natCast_mem _ 3
  have m4 : (4:K) ∈ intrinsic h := natCast_mem _ 4
  have a : Reduces O ((Y-1-C+2*(T+1)+2*G)/σ) 0 := by
    convert (exp.add (r2.mul sz)).add (r2.mul sg) using 1 <;> ring
  have da := rate105 h tan nd scale (add_mem (add_mem (sub_mem (sub_mem my (one_mem _)) mc)
    (mul_mem m2 mz)) (mul_mem m2 mg)) a
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,c1,c2] at da
  have q1 : Reduces O ((q-1)/σ) (4*z+g) := by
    convert ((((da.add exp).add dc).sub dy).sub (r2.mul dt)).sub (r2.mul dg) using 1 <;> ring
  have b : Reduces O ((q-1-4*(T+1)-G)/σ) 0 := by
    convert (q1.sub (r4.mul sz)).sub sg using 1 <;> ring
  have db := rate105 h tan nd scale (sub_mem (sub_mem (sub_mem mq (one_mem _))
    (mul_mem m4 mz)) mg) b
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,c1,c4] at db
  have bb : Reduces O ((3*(T+1)-G)/σ) 0 := by
    have e : -3*z-2*g-4*(-g)-g=0 := by
      apply ((dq.sub (r4.mul dt)).sub dg).unique
      convert db using 1
      ring
    convert (r3.mul sz).sub sg using 1
    · ring
    · linear_combination e
  have d2 := rate105 h tan nd scale (sub_mem (mul_mem m3 mz) mg) bb
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,c1,c3] at d2
  have e : 3*(-g)-g=0 := by
    apply ((r3.mul dt).sub dg).unique
    convert d2 using 1
    ring
  have gz : g=0 := by linear_combination -e/4
  have zz : 3*z-g=0 := by
    apply ((r3.mul sz).sub sg).unique
    convert bb using 1
    ring
  rcases unit with u|u
  · rw [u,gz] at zz
    norm_num at zz
  · exact one_ne_zero (u.symm.trans gz)

end QSR.Integration.Ord.AxisField.Lower

