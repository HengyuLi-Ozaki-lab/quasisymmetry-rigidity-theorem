import AnchorW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

variable {h}
private theorem numW2 (co : ConstantsIn O) (j : ℕ) :
    Pair74 h O η 1 (j:ResidueField O) 0 := by
  simpa only [map_natCast] using (Pair74.cst (h:=h) (η:=η) co (j:ℂ))

private theorem killW2 (g : Tangent69 h O η)
    {x y q : ResidueField O} (nq : q ≠ 0) (r : Pair74 h O η 1 x (q*y)) (z : x=0) : y=0 :=
  (mul_eq_zero.mp (r.zero g z)).resolve_left nq

/-- No moving solution of the constant-direction quartic. -/
theorem quarticW2 (co : ConstantsIn O) (g : Tangent69 h O η) {p q z a : ResidueField O}
    (na : a ≠ 0) (dp : Pair74 h O η 1 p q) (dz : Pair74 h O η 1 z 0)
    (da : Pair74 h O η 1 a 0)
    (eq : a^2*(4*p^4-p^3+22*p-8)+z^2*(16*p^2-14*p+8)=0) : q=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  by_contra nq
  have num := numW2 (h:=h) (η:=η) co
  have a2 := da.fixed da
  have z2 := dz.fixed dz
  have p2 := dp.times dp
  have p3 := p2.times dp
  have p4 := p3.times dp
  have eq1 : a^2*(16*p^3-3*p^2+22)+z^2*(32*p-14)=0 := by
    apply killW2 g nq _ eq
    have r := (a2.times (((((num 4).times p4).add (negPair74 p3)).add
      ((num 22).times dp)).add (negPair74 (num 8)))).add
      (z2.times ((((num 16).times p2).add (negPair74 ((num 14).times dp))).add (num 8)))
    simp only [Nat.cast_ofNat] at r
    convert r using 1 <;> ring
  have eq2 : a^2*(48*p^2-6*p)+z^2*32=0 := by
    apply killW2 g nq _ eq1
    have r := (a2.times ((((num 16).times p3).add (negPair74 ((num 3).times p2))).add
      (num 22))).add (z2.times (((num 32).times dp).add (negPair74 (num 14))))
    simp only [Nat.cast_ofNat] at r
    convert r using 1 <;> ring
  have eq3 : a^2*(96*p-6)=0 := by
    apply killW2 g nq _ eq2
    have r := (a2.times (((num 48).times p2).add (negPair74 ((num 6).times dp)))).add
      (z2.fixed (num 32))
    simp only [Nat.cast_ofNat] at r
    convert r using 1 <;> ring
  have eq4 : a^2*96=0 := by
    apply killW2 g nq _ eq3
    have r := a2.times (((num 96).times dp).add (negPair74 (num 6)))
    simp only [Nat.cast_ofNat] at r
    convert r using 1 <;> ring
  exact (mul_ne_zero (pow_ne_zero 2 na) (by norm_num)) eq4

end QSR.Integration.Ord.AxisField.Lower

