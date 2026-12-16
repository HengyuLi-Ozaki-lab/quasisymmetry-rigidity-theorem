import CommonW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 55000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} {t d : K} {g : Gauge0g O t d}
variable {k₀ s β D γ : ℂ} {X l R : ResidueField O}

noncomputable def secondP0g (k₀ s β D γ : ℂ) : ℂ :=
  8*k₀^12*(-β^2+2*s^2*β+3*D*s^2+16*s^4-2*s*γ)+
    (((16*((m.a:ℂ)^2))*(k₀^8))+(((8*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10)))*β+(((((((((-4)*((m.a:ℂ)^2))*(k₀^10))+((16*((m.a:ℂ)^4))*(k₀^4)))+((((-16)*(m.lam:ℂ))*((m.a:ℂ)^3))*(k₀^6)))+((((-4)*((r.p₂ 0):ℂ))*((m.a:ℂ)^2))*(k₀^10)))+(((28*(m.b:ℂ))*((m.a:ℂ)^3))*(k₀^8)))+((((m.b:ℂ)*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^10)))+((((2*(m.a:ℂ))*(m.b:ℂ))*((r.p₂ 2):ℂ))*(k₀^10)))+((((-12)*(m.a:ℂ))*((r.p₂ 1):ℂ))*(k₀^10))*s
      -2*(((16*((m.a:ℂ)^2))*(k₀^8))+((((-20)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10)))*s^2+3*((-24)*(k₀^12))*s^2*β+((((24*((m.a:ℂ)^2))*(k₀^8))+(((4*(m.a:ℂ))*(m.b:ℂ))*(k₀^12)))+(((28*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10)))*s^2+6*(((16*((m.a:ℂ)^2))*(k₀^8))+((((-8)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10)))*s^2

theorem jetP0g (rows : FieldRows h r) (hk : algebraMap ℂ K k₀ = k h)
    (wt : W h*t=1) (rd : Reduces O (d/t^2) R)
    (ju : Jet0g g 1 (U h) s β γ X)
    (jv : Jet0g g 2 (δ (U h)) (-s) (-2*s^2) (γ-D*s) ((l-1)*X))
    (jz : Jet0g g 3 (δ (δ (U h))) (2*s) (6*s^2) (2*D*s+4*s^3) ((l-2)*((l-1)*X))) :
    let V := 8*(putConstant g.co k₀)^12*(putConstant g.co s)*X*l*(2*l-5)
    putConstant g.co (secondP0g (m:=m) r k₀ s β D γ) + V*R = 0 ∧ (R=0 → V=0) := by
  intro V
  letI : CharZero (ResidueField O) := g.co.characteristic
  have dk : δ (k h) = 0 := by rw [← hk,Derivation.map_algebraMap]
  have jw := jetW0g h g wt
  have top : Jet0g g 0 (8*k h^12) (8*k₀^12) 0 0 0 := by
    rw [←hk,←map_pow,←map_ofNat (algebraMap ℂ K) 8,←map_mul];exact Jet0g.cst _ _
  have j2 : Jet0g g 0 (2:K) 2 0 0 0 := by simpa only [map_ofNat] using Jet0g.cst g 2
  have j5 : Jet0g g 0 (5:K) 5 0 0 0 := by simpa only [map_ofNat] using Jet0g.cst g 5
  have c0 : Jet0g g 0 (read55 h r c0W0d) (((16*((m.a:ℂ)^2))*(k₀^8))+(((8*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10))) 0 0 0 := by
    have ce : algebraMap ℂ K (((16*((m.a:ℂ)^2))*(k₀^8))+(((8*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10))) = read55 h r c0W0d := by
      change _ = (((((16:ℕ):K)*((realInclusion m.a)^2))*((k h)^8))+(((((8:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam))*((k h)^10)))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c1 : Jet0g g 0 (read55 h r c1W0d) (((((((((-4)*((m.a:ℂ)^2))*(k₀^10))+((16*((m.a:ℂ)^4))*(k₀^4)))+((((-16)*(m.lam:ℂ))*((m.a:ℂ)^3))*(k₀^6)))+((((-4)*((r.p₂ 0):ℂ))*((m.a:ℂ)^2))*(k₀^10)))+(((28*(m.b:ℂ))*((m.a:ℂ)^3))*(k₀^8)))+((((m.b:ℂ)*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^10)))+((((2*(m.a:ℂ))*(m.b:ℂ))*((r.p₂ 2):ℂ))*(k₀^10))) 0 0 0 := by
    have ce : algebraMap ℂ K (((((((((-4)*((m.a:ℂ)^2))*(k₀^10))+((16*((m.a:ℂ)^4))*(k₀^4)))+((((-16)*(m.lam:ℂ))*((m.a:ℂ)^3))*(k₀^6)))+((((-4)*((r.p₂ 0):ℂ))*((m.a:ℂ)^2))*(k₀^10)))+(((28*(m.b:ℂ))*((m.a:ℂ)^3))*(k₀^8)))+((((m.b:ℂ)*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^10)))+((((2*(m.a:ℂ))*(m.b:ℂ))*((r.p₂ 2):ℂ))*(k₀^10))) = read55 h r c1W0d := by
      change _ = (((((((((-((4:ℕ):K))*((realInclusion m.a)^2))*((k h)^10))+((((16:ℕ):K)*((realInclusion m.a)^4))*((k h)^4)))+((((-((16:ℕ):K))*(realInclusion m.lam))*((realInclusion m.a)^3))*((k h)^6)))+((((-((4:ℕ):K))*(realInclusion (r.p₂ 0)))*((realInclusion m.a)^2))*((k h)^10)))+(((((28:ℕ):K)*(realInclusion m.b))*((realInclusion m.a)^3))*((k h)^8)))+((((realInclusion m.b)*(realInclusion m.lam))*((realInclusion m.a)^2))*((k h)^10)))+((((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 2)))*((k h)^10)))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c2 : Jet0g g 0 (read55 h r c2W0d) ((((-12)*(m.a:ℂ))*((r.p₂ 1):ℂ))*(k₀^10)) 0 0 0 := by
    have ce : algebraMap ℂ K ((((-12)*(m.a:ℂ))*((r.p₂ 1):ℂ))*(k₀^10)) = read55 h r c2W0d := by
      change _ = ((((-((12:ℕ):K))*(realInclusion m.a))*(realInclusion (r.p₂ 1)))*((k h)^10))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c3 : Jet0g g 0 (read55 h r c3W0d) (((16*((m.a:ℂ)^2))*(k₀^8))+((((-20)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10))) 0 0 0 := by
    have ce : algebraMap ℂ K (((16*((m.a:ℂ)^2))*(k₀^8))+((((-20)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10))) = read55 h r c3W0d := by
      change _ = (((((16:ℕ):K)*((realInclusion m.a)^2))*((k h)^8))+((((-((20:ℕ):K))*(realInclusion m.a))*(realInclusion m.lam))*((k h)^10)))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c4⟩ := jetClean0g h r g hk c4W0d (by decide +kernel)
  have c5 : Jet0g g 0 (read55 h r c5W0d) ((-24)*(k₀^12)) 0 0 0 := by
    have ce : algebraMap ℂ K ((-24)*(k₀^12)) = read55 h r c5W0d := by
      change _ = ((-((24:ℕ):K))*((k h)^12))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c6 : Jet0g g 0 (read55 h r c6W0d) ((((24*((m.a:ℂ)^2))*(k₀^8))+(((4*(m.a:ℂ))*(m.b:ℂ))*(k₀^12)))+(((28*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10))) 0 0 0 := by
    have ce : algebraMap ℂ K ((((24*((m.a:ℂ)^2))*(k₀^8))+(((4*(m.a:ℂ))*(m.b:ℂ))*(k₀^12)))+(((28*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10))) = read55 h r c6W0d := by
      change _ = ((((((24:ℕ):K)*((realInclusion m.a)^2))*((k h)^8))+(((((4:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((k h)^12)))+(((((28:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam))*((k h)^10)))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c7⟩ := jetClean0g h r g hk c7W0d (by decide +kernel)
  have c8 : Jet0g g 0 (read55 h r c8W0d) (((16*((m.a:ℂ)^2))*(k₀^8))+((((-8)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10))) 0 0 0 := by
    have ce : algebraMap ℂ K (((16*((m.a:ℂ)^2))*(k₀^8))+((((-8)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^10))) = read55 h r c8W0d := by
      change _ = (((((16:ℕ):K)*((realInclusion m.a)^2))*((k h)^8))+((((-((8:ℕ):K))*(realInclusion m.a))*(realInclusion m.lam))*((k h)^10)))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c9⟩ := jetClean0g h r g hk c9W0d (by decide +kernel)
  have main := top.mul (((((jw.sq.mul ju.sq).neg).add (((j5.mul jw).mul ju).mul jv)).add
    ((j2.mul ju).mul jz)).add (j2.mul jv.sq))
  have q0 := ((c0.mul jw.sq).mul ju).raise
  have q1 := (c1.mul jw.sq).raise.raise
  have q2 := ((c2.mul jw).mul ju).raise.raise
  have q3 := ((c3.mul jw).mul jv).raise
  have q4 := (c4.mul jw).raise.raise.raise
  have q5 := (c5.mul ju.cube).raise
  have q6 := (c6.mul ju.sq).raise.raise
  have q7 := (c7.mul ju).raise.raise.raise
  have q8 := (c8.mul jz).raise
  have q9 := c9.raise.raise.raise.raise
  have rest := (((((((((q0.add q1).add q2).add q3).add q4).add q5).add q6).add q7).add q8).add q9)
  have out := (main.add rest).zero (physical0d h r rows dk) rd
  dsimp only [V,secondP0g]
  simp only [zero_mul,mul_zero,add_zero,zero_add,neg_zero,mul_one,one_mul,one_pow,
    map_mul,map_pow,map_neg,map_ofNat,map_one,map_zero] at out
  convert out using 2
  all_goals (try simp only [map_mul,map_add,map_neg,map_sub,map_pow,map_ofNat,map_one,map_zero]) <;> ring

end QSR.Integration.Ord.AxisField.Lower
