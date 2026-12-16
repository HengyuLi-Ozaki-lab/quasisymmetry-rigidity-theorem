import Final2w
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.First2x
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

theorem in_family {v t p q Q n b M : ResidueField O} {s : ℂ}
    (g : Tangent69 h O (X h)⁻¹) (d : Null2g h O co s v t p q Q n b M)
    (hp : p= -2) (hq : q=0) :
    b=4*n ∧ M=(2-n)*n ∧ n+1≠0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  rcases d.fixed hq with ⟨_,bn,eq⟩|⟨z,_⟩
  · refine ⟨bn,eq,?_⟩
    intro bad
    have one := Pair74.cst (h:=h) (η:=(X h)⁻¹) co 1
    rw [map_one] at one
    have term := (d.dn.add one).zero g bad
    have n1 : n= -1 := by linear_combination bad
    rw [eq,n1] at term
    norm_num at term
  rcases z with hz|hz <;> rw [hp] at hz <;> norm_num at hz

/-- Clear the denominators before differentiating. The unknown coefficients
    are first integrals, and need not be expressed in terms of the profiles. -/
theorem transport (g : Tangent69 h O η) (c : ConstantsIn O)
    {t w I c₁ c₂ Y Y' : ResidueField O}
    (nt : t ≠ 0) (dt : Pair74 h O η 1 t (4*t)) (dw : Pair74 h O η 1 w 0)
    (di : Pair74 h O η 1 I 0) (d₁ : Pair74 h O η 1 c₁ 0) (d₂ : Pair74 h O η 1 c₂ 0)
    (dy : Pair74 h O η 1 Y Y')
    (jet : t^3*Y=69*t^3+c₁*t^2+c₂*t-384*I)
    (flow : 2*t^3*Y'= -16*t^3*Y-(1024*I+16*t^3-64*w*t^2)+4096*I-32*t^3) :
    False := by
  letI : CharZero (ResidueField O) := c.characteristic
  have sq := dt.times dt
  have cb := sq.times dt
  have a := ((((cb.times dy).add (negPair74 (cb.num 69))).add
    (negPair74 (d₁.times sq))).add (negPair74 (d₂.times dt))).add (di.num 384)
  simp only [Nat.cast_ofNat] at a
  have dj := a.zero g (by linear_combination jet)
  have obs : 576*t+4*c₁-32*w=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nt)
    rw [mul_zero]
    linear_combination -dj + 4 * jet + flow / 2
  have b := ((dt.num 576).add (d₁.num 4)).add (negPair74 (dw.num 32))
  simp only [Nat.cast_ofNat] at b
  have z := b.zero g (by linear_combination obs)
  exact nt (by linear_combination z / 2304)

end QSR.Integration.Ord.AxisField.Lower.First2x
