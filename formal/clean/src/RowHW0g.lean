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

noncomputable def secondH0g (k₀ s β D γ : ℂ) : ℂ :=
    ((672*((m.a:ℂ)^2))*(k₀^12))*(γ) +
    ((288*((m.a:ℂ)^2))*(k₀^12))*(γ-D*s) +
    ((((-216)*((r.p₂ 1):ℂ))*((m.a:ℂ)^3))*(k₀^10))*(1) +
    ((-216)*(k₀^16))*(3*s^2*γ+3*s*β^2) +
    ((8*(k₀^12))*((((263*((m.a:ℂ)^2))+(((-3)*((r.p₂ 2):ℂ))*(k₀^2)))+(((5*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))+(((24*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2))))*(2*s*β) +
    (((2*(m.a:ℂ))*(k₀^8))*(((((((((3800*((m.a:ℂ)^3))+((((-1496)*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^2)))+((((-36)*(m.a:ℂ))*((r.p₂ 0):ℂ))*(k₀^6)))+((((-18)*(m.a:ℂ))*(k₀^4))*((m.lam:ℂ)^2)))+(((12*(m.lam:ℂ))*((r.p₂ 2):ℂ))*(k₀^4)))+(((18*(m.b:ℂ))*((r.p₂ 2):ℂ))*(k₀^6)))+(((24*(m.a:ℂ))*((r.p₂ 2):ℂ))*(k₀^2)))+(((632*(m.b:ℂ))*((m.a:ℂ)^2))*(k₀^4)))+(((((-11)*(m.a:ℂ))*(m.b:ℂ))*(m.lam:ℂ))*(k₀^6))))*(s) +
    (((-264)*((m.a:ℂ)^2))*(k₀^12))*(2*D*s+4*s^3) +
    (792*(k₀^16))*(s^2*(γ-D*s)-4*s^3*β-s*β^2-2*s^2*γ) +
    ((((-144)*(m.a:ℂ))*((r.p₂ 1):ℂ))*(k₀^14))*(s^2) +
    ((4*(k₀^12))*((((46*((m.a:ℂ)^2))+((30*((r.p₂ 2):ℂ))*(k₀^2)))+((((-135)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))+((((-50)*(m.a:ℂ))*(m.b:ℂ))*(k₀^4))))*(-s*β-2*s^3) +
    (((2*(m.a:ℂ))*(k₀^8))*(((((((((-712)*((m.a:ℂ)^3))+(((-6)*(m.a:ℂ))*(k₀^6)))+((((-30)*(m.lam:ℂ))*((r.p₂ 2):ℂ))*(k₀^4)))+((((-16)*(m.b:ℂ))*((m.a:ℂ)^2))*(k₀^4)))+(((24*(m.a:ℂ))*((r.p₂ 2):ℂ))*(k₀^2)))+(((45*(m.a:ℂ))*(k₀^4))*((m.lam:ℂ)^2)))+(((86*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^2)))+((((50*(m.a:ℂ))*(m.b:ℂ))*(m.lam:ℂ))*(k₀^6))))*(-s) +
    ((48*((m.a:ℂ)^2))*(k₀^12))*(-8*D*s-28*s^3) +
    ((-528)*(k₀^16))*(4*s^3*β) +
    ((12*(k₀^12))*((((112*((m.a:ℂ)^2))+(((-6)*((r.p₂ 2):ℂ))*(k₀^2)))+(((12*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))+(((57*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2))))*(s^3) +
    (192*(k₀^16))*(s^2*(2*D*s+4*s^3)+12*s^3*β+2*s*β^2+4*s^2*γ) +
    (192*(k₀^16))*(s^2*γ+4*s^3*β+s*(4*s^4-2*s*(γ-D*s))) +
    ((((-72)*(m.a:ℂ))*((r.p₂ 1):ℂ))*(k₀^14))*(-s^2) +
    ((8*(k₀^12))*((((77*((m.a:ℂ)^2))+((6*((r.p₂ 2):ℂ))*(k₀^2)))+((((-21)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))+((((-10)*(m.a:ℂ))*(m.b:ℂ))*(k₀^4))))*(2*s*β+6*s^3) +
    ((8*(k₀^12))*((((59*((m.a:ℂ)^2))+((6*((r.p₂ 2):ℂ))*(k₀^2)))+((((-10)*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))+((((-9)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2))))*(4*s^3) +
    (((4*(m.a:ℂ))*(k₀^8))*((((((((118*((m.a:ℂ)^3))+(((-3)*(m.a:ℂ))*(k₀^6)))+((((-71)*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^2)))+((((-32)*(m.b:ℂ))*((m.a:ℂ)^2))*(k₀^4)))+((((-6)*(m.lam:ℂ))*((r.p₂ 2):ℂ))*(k₀^4)))+(((9*(m.a:ℂ))*(k₀^4))*((m.lam:ℂ)^2)))+(((12*(m.a:ℂ))*((r.p₂ 2):ℂ))*(k₀^2)))+((((10*(m.a:ℂ))*(m.b:ℂ))*(m.lam:ℂ))*(k₀^6))))*(2*s)

theorem jetH0g (rows : FieldRows h r) (hk : algebraMap ℂ K k₀ = k h)
    (wt : W h*t=1) (rd : Reduces O (d/t^2) R)
    (ju : Jet0g g 1 (U h) s β γ X)
    (jv : Jet0g g 2 (δ (U h)) (-s) (-2*s^2) (γ-D*s) ((l-1)*X))
    (jz : Jet0g g 3 (δ (δ (U h))) (2*s) (6*s^2) (2*D*s+4*s^3) ((l-2)*((l-1)*X)))
    (jj : Jet0g g 4 (δ (δ (δ (U h)))) (-6*s) (-24*s^2) (-8*D*s-28*s^3) ((l-3)*((l-2)*((l-1)*X))))
    (rel : (m.a:ℂ)^2+k₀^4*s^2=0) :
    let V := 24*(putConstant g.co (m.a:ℂ))^2*(putConstant g.co k₀)^12*X*
      (2*l^3-31*l^2+74*l+36)
    putConstant g.co (secondH0g (m:=m) r k₀ s β D γ) + V*R = 0 ∧ (R=0 → V=0) := by
  intro V
  letI : CharZero (ResidueField O) := g.co.characteristic
  have dk : δ (k h) = 0 := by rw [← hk,Derivation.map_algebraMap]
  have jw := jetW0g h g wt
  obtain ⟨ew,eu⟩ := defs0e h r
  rw [←ew] at jw
  rw [←eu] at ju jv jz jj
  have c0 : Jet0g g 0 (read55 h r cH0e_0) ((672*((m.a:ℂ)^2))*(k₀^12)) 0 0 0 := by
    have ce : algebraMap ℂ K ((672*((m.a:ℂ)^2))*(k₀^12)) = read55 h r cH0e_0 := by
      change _ = ((((672:ℕ):K)*((realInclusion m.a)^2))*((k h)^12))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c1⟩ := jetClean0g h r g hk cH0e_1 (by decide +kernel)
  have c2 : Jet0g g 0 (read55 h r cH0e_2) ((288*((m.a:ℂ)^2))*(k₀^12)) 0 0 0 := by
    have ce : algebraMap ℂ K ((288*((m.a:ℂ)^2))*(k₀^12)) = read55 h r cH0e_2 := by
      change _ = ((((288:ℕ):K)*((realInclusion m.a)^2))*((k h)^12))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c3 : Jet0g g 0 (read55 h r cH0e_3) ((((-216)*((r.p₂ 1):ℂ))*((m.a:ℂ)^3))*(k₀^10)) 0 0 0 := by
    have ce : algebraMap ℂ K ((((-216)*((r.p₂ 1):ℂ))*((m.a:ℂ)^3))*(k₀^10)) = read55 h r cH0e_3 := by
      change _ = ((((-((216:ℕ):K))*(realInclusion (r.p₂ 1)))*((realInclusion m.a)^3))*((k h)^10))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c4 : Jet0g g 0 (read55 h r cH0e_4) ((-216)*(k₀^16)) 0 0 0 := by
    have ce : algebraMap ℂ K ((-216)*(k₀^16)) = read55 h r cH0e_4 := by
      change _ = ((-((216:ℕ):K))*((k h)^16))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c5 : Jet0g g 0 (read55 h r cH0e_5) ((8*(k₀^12))*((((263*((m.a:ℂ)^2))+(((-3)*((r.p₂ 2):ℂ))*(k₀^2)))+(((5*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))+(((24*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))) 0 0 0 := by
    have ce : algebraMap ℂ K ((8*(k₀^12))*((((263*((m.a:ℂ)^2))+(((-3)*((r.p₂ 2):ℂ))*(k₀^2)))+(((5*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))+(((24*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))) = read55 h r cH0e_5 := by
      change _ = ((((8:ℕ):K)*((k h)^12))*((((((263:ℕ):K)*((realInclusion m.a)^2))+(((-((3:ℕ):K))*(realInclusion (r.p₂ 2)))*((k h)^2)))+(((((5:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((k h)^4)))+(((((24:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam))*((k h)^2))))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c6 : Jet0g g 0 (read55 h r cH0e_6) (((2*(m.a:ℂ))*(k₀^8))*(((((((((3800*((m.a:ℂ)^3))+((((-1496)*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^2)))+((((-36)*(m.a:ℂ))*((r.p₂ 0):ℂ))*(k₀^6)))+((((-18)*(m.a:ℂ))*(k₀^4))*((m.lam:ℂ)^2)))+(((12*(m.lam:ℂ))*((r.p₂ 2):ℂ))*(k₀^4)))+(((18*(m.b:ℂ))*((r.p₂ 2):ℂ))*(k₀^6)))+(((24*(m.a:ℂ))*((r.p₂ 2):ℂ))*(k₀^2)))+(((632*(m.b:ℂ))*((m.a:ℂ)^2))*(k₀^4)))+(((((-11)*(m.a:ℂ))*(m.b:ℂ))*(m.lam:ℂ))*(k₀^6)))) 0 0 0 := by
    have ce : algebraMap ℂ K (((2*(m.a:ℂ))*(k₀^8))*(((((((((3800*((m.a:ℂ)^3))+((((-1496)*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^2)))+((((-36)*(m.a:ℂ))*((r.p₂ 0):ℂ))*(k₀^6)))+((((-18)*(m.a:ℂ))*(k₀^4))*((m.lam:ℂ)^2)))+(((12*(m.lam:ℂ))*((r.p₂ 2):ℂ))*(k₀^4)))+(((18*(m.b:ℂ))*((r.p₂ 2):ℂ))*(k₀^6)))+(((24*(m.a:ℂ))*((r.p₂ 2):ℂ))*(k₀^2)))+(((632*(m.b:ℂ))*((m.a:ℂ)^2))*(k₀^4)))+(((((-11)*(m.a:ℂ))*(m.b:ℂ))*(m.lam:ℂ))*(k₀^6)))) = read55 h r cH0e_6 := by
      change _ = (((((2:ℕ):K)*(realInclusion m.a))*((k h)^8))*(((((((((((3800:ℕ):K)*((realInclusion m.a)^3))+((((-((1496:ℕ):K))*(realInclusion m.lam))*((realInclusion m.a)^2))*((k h)^2)))+((((-((36:ℕ):K))*(realInclusion m.a))*(realInclusion (r.p₂ 0)))*((k h)^6)))+((((-((18:ℕ):K))*(realInclusion m.a))*((k h)^4))*((realInclusion m.lam)^2)))+(((((12:ℕ):K)*(realInclusion m.lam))*(realInclusion (r.p₂ 2)))*((k h)^4)))+(((((18:ℕ):K)*(realInclusion m.b))*(realInclusion (r.p₂ 2)))*((k h)^6)))+(((((24:ℕ):K)*(realInclusion m.a))*(realInclusion (r.p₂ 2)))*((k h)^2)))+(((((632:ℕ):K)*(realInclusion m.b))*((realInclusion m.a)^2))*((k h)^4)))+(((((-((11:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*((k h)^6))))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c7 : Jet0g g 0 (read55 h r cH0e_7) (((-264)*((m.a:ℂ)^2))*(k₀^12)) 0 0 0 := by
    have ce : algebraMap ℂ K (((-264)*((m.a:ℂ)^2))*(k₀^12)) = read55 h r cH0e_7 := by
      change _ = (((-((264:ℕ):K))*((realInclusion m.a)^2))*((k h)^12))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c8⟩ := jetClean0g h r g hk cH0e_8 (by decide +kernel)
  have c9 : Jet0g g 0 (read55 h r cH0e_9) (792*(k₀^16)) 0 0 0 := by
    have ce : algebraMap ℂ K (792*(k₀^16)) = read55 h r cH0e_9 := by
      change _ = (((792:ℕ):K)*((k h)^16))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c10 : Jet0g g 0 (read55 h r cH0e_10) ((((-144)*(m.a:ℂ))*((r.p₂ 1):ℂ))*(k₀^14)) 0 0 0 := by
    have ce : algebraMap ℂ K ((((-144)*(m.a:ℂ))*((r.p₂ 1):ℂ))*(k₀^14)) = read55 h r cH0e_10 := by
      change _ = ((((-((144:ℕ):K))*(realInclusion m.a))*(realInclusion (r.p₂ 1)))*((k h)^14))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c11 : Jet0g g 0 (read55 h r cH0e_11) ((4*(k₀^12))*((((46*((m.a:ℂ)^2))+((30*((r.p₂ 2):ℂ))*(k₀^2)))+((((-135)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))+((((-50)*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))) 0 0 0 := by
    have ce : algebraMap ℂ K ((4*(k₀^12))*((((46*((m.a:ℂ)^2))+((30*((r.p₂ 2):ℂ))*(k₀^2)))+((((-135)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))+((((-50)*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))) = read55 h r cH0e_11 := by
      change _ = ((((4:ℕ):K)*((k h)^12))*((((((46:ℕ):K)*((realInclusion m.a)^2))+((((30:ℕ):K)*(realInclusion (r.p₂ 2)))*((k h)^2)))+((((-((135:ℕ):K))*(realInclusion m.a))*(realInclusion m.lam))*((k h)^2)))+((((-((50:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*((k h)^4))))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c12⟩ := jetClean0g h r g hk cH0e_12 (by decide +kernel)
  have c13 : Jet0g g 0 (read55 h r cH0e_13) (((2*(m.a:ℂ))*(k₀^8))*(((((((((-712)*((m.a:ℂ)^3))+(((-6)*(m.a:ℂ))*(k₀^6)))+((((-30)*(m.lam:ℂ))*((r.p₂ 2):ℂ))*(k₀^4)))+((((-16)*(m.b:ℂ))*((m.a:ℂ)^2))*(k₀^4)))+(((24*(m.a:ℂ))*((r.p₂ 2):ℂ))*(k₀^2)))+(((45*(m.a:ℂ))*(k₀^4))*((m.lam:ℂ)^2)))+(((86*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^2)))+((((50*(m.a:ℂ))*(m.b:ℂ))*(m.lam:ℂ))*(k₀^6)))) 0 0 0 := by
    have ce : algebraMap ℂ K (((2*(m.a:ℂ))*(k₀^8))*(((((((((-712)*((m.a:ℂ)^3))+(((-6)*(m.a:ℂ))*(k₀^6)))+((((-30)*(m.lam:ℂ))*((r.p₂ 2):ℂ))*(k₀^4)))+((((-16)*(m.b:ℂ))*((m.a:ℂ)^2))*(k₀^4)))+(((24*(m.a:ℂ))*((r.p₂ 2):ℂ))*(k₀^2)))+(((45*(m.a:ℂ))*(k₀^4))*((m.lam:ℂ)^2)))+(((86*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^2)))+((((50*(m.a:ℂ))*(m.b:ℂ))*(m.lam:ℂ))*(k₀^6)))) = read55 h r cH0e_13 := by
      change _ = (((((2:ℕ):K)*(realInclusion m.a))*((k h)^8))*(((((((((-((712:ℕ):K))*((realInclusion m.a)^3))+(((-((6:ℕ):K))*(realInclusion m.a))*((k h)^6)))+((((-((30:ℕ):K))*(realInclusion m.lam))*(realInclusion (r.p₂ 2)))*((k h)^4)))+((((-((16:ℕ):K))*(realInclusion m.b))*((realInclusion m.a)^2))*((k h)^4)))+(((((24:ℕ):K)*(realInclusion m.a))*(realInclusion (r.p₂ 2)))*((k h)^2)))+(((((45:ℕ):K)*(realInclusion m.a))*((k h)^4))*((realInclusion m.lam)^2)))+(((((86:ℕ):K)*(realInclusion m.lam))*((realInclusion m.a)^2))*((k h)^2)))+((((((50:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*((k h)^6))))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c14 : Jet0g g 0 (read55 h r cH0e_14) ((48*((m.a:ℂ)^2))*(k₀^12)) 0 0 0 := by
    have ce : algebraMap ℂ K ((48*((m.a:ℂ)^2))*(k₀^12)) = read55 h r cH0e_14 := by
      change _ = ((((48:ℕ):K)*((realInclusion m.a)^2))*((k h)^12))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c15⟩ := jetClean0g h r g hk cH0e_15 (by decide +kernel)
  have c16 : Jet0g g 0 (read55 h r cH0e_16) ((-528)*(k₀^16)) 0 0 0 := by
    have ce : algebraMap ℂ K ((-528)*(k₀^16)) = read55 h r cH0e_16 := by
      change _ = ((-((528:ℕ):K))*((k h)^16))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c17 : Jet0g g 0 (read55 h r cH0e_17) ((12*(k₀^12))*((((112*((m.a:ℂ)^2))+(((-6)*((r.p₂ 2):ℂ))*(k₀^2)))+(((12*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))+(((57*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))) 0 0 0 := by
    have ce : algebraMap ℂ K ((12*(k₀^12))*((((112*((m.a:ℂ)^2))+(((-6)*((r.p₂ 2):ℂ))*(k₀^2)))+(((12*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))+(((57*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))) = read55 h r cH0e_17 := by
      change _ = ((((12:ℕ):K)*((k h)^12))*((((((112:ℕ):K)*((realInclusion m.a)^2))+(((-((6:ℕ):K))*(realInclusion (r.p₂ 2)))*((k h)^2)))+(((((12:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((k h)^4)))+(((((57:ℕ):K)*(realInclusion m.a))*(realInclusion m.lam))*((k h)^2))))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c18 : Jet0g g 0 (read55 h r cH0e_18) (192*(k₀^16)) 0 0 0 := by
    have ce : algebraMap ℂ K (192*(k₀^16)) = read55 h r cH0e_18 := by
      change _ = (((192:ℕ):K)*((k h)^16))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c19⟩ := jetClean0g h r g hk cH0e_19 (by decide +kernel)
  have c20 : Jet0g g 0 (read55 h r cH0e_20) (192*(k₀^16)) 0 0 0 := by
    have ce : algebraMap ℂ K (192*(k₀^16)) = read55 h r cH0e_20 := by
      change _ = (((192:ℕ):K)*((k h)^16))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c21 : Jet0g g 0 (read55 h r cH0e_21) ((((-72)*(m.a:ℂ))*((r.p₂ 1):ℂ))*(k₀^14)) 0 0 0 := by
    have ce : algebraMap ℂ K ((((-72)*(m.a:ℂ))*((r.p₂ 1):ℂ))*(k₀^14)) = read55 h r cH0e_21 := by
      change _ = ((((-((72:ℕ):K))*(realInclusion m.a))*(realInclusion (r.p₂ 1)))*((k h)^14))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  have c22 : Jet0g g 0 (read55 h r cH0e_22) ((8*(k₀^12))*((((77*((m.a:ℂ)^2))+((6*((r.p₂ 2):ℂ))*(k₀^2)))+((((-21)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))+((((-10)*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))) 0 0 0 := by
    have ce : algebraMap ℂ K ((8*(k₀^12))*((((77*((m.a:ℂ)^2))+((6*((r.p₂ 2):ℂ))*(k₀^2)))+((((-21)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))+((((-10)*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))) = read55 h r cH0e_22 := by
      change _ = ((((8:ℕ):K)*((k h)^12))*((((((77:ℕ):K)*((realInclusion m.a)^2))+((((6:ℕ):K)*(realInclusion (r.p₂ 2)))*((k h)^2)))+((((-((21:ℕ):K))*(realInclusion m.a))*(realInclusion m.lam))*((k h)^2)))+((((-((10:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*((k h)^4))))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c23⟩ := jetClean0g h r g hk cH0e_23 (by decide +kernel)
  have c24 : Jet0g g 0 (read55 h r cH0e_24) ((8*(k₀^12))*((((59*((m.a:ℂ)^2))+((6*((r.p₂ 2):ℂ))*(k₀^2)))+((((-10)*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))+((((-9)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))) 0 0 0 := by
    have ce : algebraMap ℂ K ((8*(k₀^12))*((((59*((m.a:ℂ)^2))+((6*((r.p₂ 2):ℂ))*(k₀^2)))+((((-10)*(m.a:ℂ))*(m.b:ℂ))*(k₀^4)))+((((-9)*(m.a:ℂ))*(m.lam:ℂ))*(k₀^2)))) = read55 h r cH0e_24 := by
      change _ = ((((8:ℕ):K)*((k h)^12))*((((((59:ℕ):K)*((realInclusion m.a)^2))+((((6:ℕ):K)*(realInclusion (r.p₂ 2)))*((k h)^2)))+((((-((10:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*((k h)^4)))+((((-((9:ℕ):K))*(realInclusion m.a))*(realInclusion m.lam))*((k h)^2))))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c25⟩ := jetClean0g h r g hk cH0e_25 (by decide +kernel)
  have c26 : Jet0g g 0 (read55 h r cH0e_26) (((4*(m.a:ℂ))*(k₀^8))*((((((((118*((m.a:ℂ)^3))+(((-3)*(m.a:ℂ))*(k₀^6)))+((((-71)*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^2)))+((((-32)*(m.b:ℂ))*((m.a:ℂ)^2))*(k₀^4)))+((((-6)*(m.lam:ℂ))*((r.p₂ 2):ℂ))*(k₀^4)))+(((9*(m.a:ℂ))*(k₀^4))*((m.lam:ℂ)^2)))+(((12*(m.a:ℂ))*((r.p₂ 2):ℂ))*(k₀^2)))+((((10*(m.a:ℂ))*(m.b:ℂ))*(m.lam:ℂ))*(k₀^6)))) 0 0 0 := by
    have ce : algebraMap ℂ K (((4*(m.a:ℂ))*(k₀^8))*((((((((118*((m.a:ℂ)^3))+(((-3)*(m.a:ℂ))*(k₀^6)))+((((-71)*(m.lam:ℂ))*((m.a:ℂ)^2))*(k₀^2)))+((((-32)*(m.b:ℂ))*((m.a:ℂ)^2))*(k₀^4)))+((((-6)*(m.lam:ℂ))*((r.p₂ 2):ℂ))*(k₀^4)))+(((9*(m.a:ℂ))*(k₀^4))*((m.lam:ℂ)^2)))+(((12*(m.a:ℂ))*((r.p₂ 2):ℂ))*(k₀^2)))+((((10*(m.a:ℂ))*(m.b:ℂ))*(m.lam:ℂ))*(k₀^6)))) = read55 h r cH0e_26 := by
      change _ = (((((4:ℕ):K)*(realInclusion m.a))*((k h)^8))*((((((((((118:ℕ):K)*((realInclusion m.a)^3))+(((-((3:ℕ):K))*(realInclusion m.a))*((k h)^6)))+((((-((71:ℕ):K))*(realInclusion m.lam))*((realInclusion m.a)^2))*((k h)^2)))+((((-((32:ℕ):K))*(realInclusion m.b))*((realInclusion m.a)^2))*((k h)^4)))+((((-((6:ℕ):K))*(realInclusion m.lam))*(realInclusion (r.p₂ 2)))*((k h)^4)))+(((((9:ℕ):K)*(realInclusion m.a))*((k h)^4))*((realInclusion m.lam)^2)))+(((((12:ℕ):K)*(realInclusion m.a))*(realInclusion (r.p₂ 2)))*((k h)^2)))+((((((10:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*((k h)^6))))
      simp only [map_pow,map_neg,map_mul,map_add,map_ofNat,Nat.cast_ofNat,hk]
      all_goals rfl
    rw [←ce]; exact Jet0g.cst _ _
  obtain ⟨_,c27⟩ := jetClean0g h r g hk cH0e_27 (by decide +kernel)
  have t0 := ((c0.mul jw.four).mul ju)
  have t1 := (c1.mul jw.four).raise
  have t2 := ((c2.mul jw.cube).mul jv)
  have t3 := (c3.mul jw.cube).raise.raise
  have t4 := ((c4.mul jw.sq).mul ju.cube)
  have t5 := ((c5.mul jw.sq).mul ju.sq).raise
  have t6 := ((c6.mul jw.sq).mul ju).raise.raise
  have t7 := ((c7.mul jw.sq).mul jz)
  have t8 := (c8.mul jw.sq).raise.raise.raise
  have t9 := (((c9.mul jw).mul ju.sq).mul jv)
  have t10 := ((c10.mul jw).mul ju.sq).raise.raise
  have t11 := (((c11.mul jw).mul ju).mul jv).raise
  have t12 := ((c12.mul jw).mul ju).raise.raise.raise
  have t13 := ((c13.mul jw).mul jv).raise.raise
  have t14 := ((c14.mul jw).mul jj)
  have t15 := (c15.mul jw).raise.raise.raise.raise
  have t16 := (c16.mul ju.four).raise
  have t17 := (c17.mul ju.cube).raise.raise
  have t18 := ((c18.mul ju.sq).mul jz)
  have t19 := (c19.mul ju.sq).raise.raise.raise
  have t20 := ((c20.mul ju).mul jv.sq)
  have t21 := ((c21.mul ju).mul jv).raise.raise
  have t22 := ((c22.mul ju).mul jz).raise
  have t23 := (c23.mul ju).raise.raise.raise.raise
  have t24 := (c24.mul jv.sq).raise
  have t25 := (c25.mul jv).raise.raise.raise
  have t26 := (c26.mul jz).raise.raise
  have t27 := c27.raise.raise.raise.raise.raise
  have calc0 := ((((t0.add (t1.add t2)).add ((t3.add t4).add (t5.add t6))).add ((t7.add (t8.add t9)).add ((t10.add t11).add (t12.add t13)))).add (((t14.add (t15.add t16)).add ((t17.add t18).add (t19.add t20))).add ((t21.add (t22.add t23)).add ((t24.add t25).add (t26.add t27)))))
  have out := calc0.zero (rowH0e_zero h r rows dk) rd
  have rel' := congrArg (putConstant g.co) rel
  simp only [map_add,map_pow,map_mul,map_zero] at rel'
  have cmp : ∀ {a b : ℂ} {x y : ResidueField O},
      putConstant g.co a + x*R = 0 ∧ (R=0 → x=0) → a=b → x=y →
      putConstant g.co b + y*R = 0 ∧ (R=0 → y=0) := by
    rintro a b x y h₁ rfl rfl; exact h₁
  refine cmp out ?_ ?_
  · unfold secondH0g
    simp only [zero_mul,mul_zero,add_zero,zero_add,neg_zero,mul_one,one_mul,one_pow]
    ring
  · dsimp only [V]
    simp only [zero_mul,mul_zero,add_zero,zero_add,neg_zero,mul_one,one_mul,one_pow,
      map_mul,map_pow,map_neg,map_ofNat,map_one,map_zero]
    linear_combination (putConstant g.co k₀)^12 * X *
      (-1272+408*(l-1)+192*(l-2)*(l-1)) * rel'

end QSR.Integration.Ord.AxisField.Lower
