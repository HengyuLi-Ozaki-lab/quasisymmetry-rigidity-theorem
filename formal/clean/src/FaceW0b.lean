import LowW0b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 9600000
set_option maxRecDepth 18000

noncomputable def faceP0b : Term55 :=
  (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit 51) (.pow (.atom 2) 2)) (.pow (.atom 1) 2)) (.pow (.atom 23) 2))
    (.mul (.mul (.mul (.lit 18) (.pow (.atom 2) 2)) (.pow (.atom 1) 3)) (.atom 24)))
    (.mul (.lit 4) (.pow (.atom 24) 2)))
    (.mul (.mul (.lit 4) (.atom 23)) (.atom 25)))
    (.mul (.mul (.lit 11) (.atom 2)) (.pow (.atom 23) 3)))
    (.mul (.mul (.mul (.mul (.lit 34) (.atom 2)) (.atom 1)) (.atom 23)) (.atom 24)))
    (.mul (.mul (.mul (.lit 4) (.atom 2)) (.pow (.atom 1) 2)) (.atom 25)))
    (.mul (.mul (.lit 1) (.pow (.atom 2) 4)) (.pow (.atom 1) 6)))
    (.mul (.mul (.mul (.lit 25) (.pow (.atom 2) 3)) (.pow (.atom 1) 4)) (.atom 23)))

noncomputable def remP0b : Term55 :=
   .sub (.mul (.mul (.lit 2) (.atom 2)) originalP59) (.mul (.pow (.atom 0) 4) faceP0b)

set_option maxHeartbeats 370000000 in
theorem certP0b : check0b 4 2 (runCode remP0b) = true := by decide +kernel

noncomputable def polP0b {F : Type} [Field F] (b x y z : F) : F :=
  ((51:ℕ):F)*b^2*x^2 +
    ((18:ℕ):F)*b^2*y +
    ((4:ℕ):F)*y^2 +
    ((4:ℕ):F)*x*z +
    ((11:ℕ):F)*b*x^3 +
    ((34:ℕ):F)*b*x*y +
    ((4:ℕ):F)*b*z +
    ((1:ℕ):F)*b^4 +
    ((25:ℕ):F)*b^3*x

theorem redP0b {F : Type} [Field F] {O : ValuationSubring F} {b x y z : F}
    {B X Y Z : ResidueField O} (rb : Reduces O b B) (rx : Reduces O x X)
    (ry : Reduces O y Y) (rz : Reduces O z Z) :
    Reduces O (polP0b b x y z) (polP0b B X Y Z) := by
  have nat (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  exact (((((((((((nat 51).mul (rb.pow 2)).mul (rx.pow 2)).add
    (((nat 18).mul (rb.pow 2)).mul ry)).add
    ((nat 4).mul (ry.pow 2))).add
    (((nat 4).mul rx).mul rz)).add
    (((nat 11).mul rb).mul (rx.pow 3))).add
    ((((nat 34).mul rb).mul rx).mul ry)).add
    (((nat 4).mul rb).mul rz)).add
    ((nat 1).mul (rb.pow 4))).add
    (((nat 25).mul (rb.pow 3)).mul rx))

noncomputable def rawP0b {F : Type} [Field F] (a w x y z : F) : F :=
  ((51:ℕ):F)*a^2*w^2*x^2 +
    ((18:ℕ):F)*a^2*w^3*y +
    ((4:ℕ):F)*y^2 +
    ((4:ℕ):F)*x*z +
    ((11:ℕ):F)*a*x^3 +
    ((34:ℕ):F)*a*w*x*y +
    ((4:ℕ):F)*a*w^2*z +
    ((1:ℕ):F)*a^4*w^6 +
    ((25:ℕ):F)*a^3*w^4*x

theorem scaleP0b {F : Type} [Field F] (a t w x y z : F) (nw : w ≠ 0) :
    t^4 * w⁻¹^2 * rawP0b a w x y z = polP0b (a*(t*w)) (t*x/w) (t^2*y/w) (t^3*z/w) := by
  unfold rawP0b polP0b
  simp only [mul_add]
  repeat' apply congrArg₂ (· + ·)
  all_goals field_simp [nw] <;> ring

noncomputable def faceH0b : Term55 :=
  (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.lit 374) (.pow (.atom 2) 4)) (.pow (.atom 1) 6)) (.atom 23))
    (.mul (.mul (.mul (.lit 912) (.pow (.atom 2) 3)) (.pow (.atom 1) 4)) (.pow (.atom 23) 2)))
    (.mul (.mul (.mul (.lit 550) (.pow (.atom 2) 2)) (.pow (.atom 1) 2)) (.pow (.atom 23) 3)))
    (.mul (.mul (.mul (.mul (.lit 560) (.pow (.atom 2) 2)) (.pow (.atom 1) 3)) (.atom 23)) (.atom 24)))
    (.mul (.mul (.mul (.lit 237) (.pow (.atom 2) 3)) (.pow (.atom 1) 5)) (.atom 24)))
    (.mul (.mul (.lit 81) (.atom 2)) (.pow (.atom 23) 4)))
    (.mul (.mul (.mul (.mul (.lit 243) (.atom 2)) (.atom 1)) (.pow (.atom 23) 2)) (.atom 24)))
    (.mul (.mul (.mul (.lit 44) (.pow (.atom 2) 2)) (.pow (.atom 1) 4)) (.atom 25)))
    (.mul (.mul (.mul (.mul (.lit 68) (.atom 2)) (.pow (.atom 1) 2)) (.atom 23)) (.atom 25)))
    (.mul (.mul (.lit 24) (.pow (.atom 23) 2)) (.atom 25)))
    (.mul (.mul (.lit 11) (.pow (.atom 2) 5)) (.pow (.atom 1) 8)))
    (.mul (.mul (.lit 24) (.atom 23)) (.pow (.atom 24) 2)))
    (.mul (.mul (.mul (.lit 44) (.atom 2)) (.pow (.atom 1) 2)) (.pow (.atom 24) 2)))

noncomputable def remH0b : Term55 :=
   .add (.mul (.lit 12) originalH59) (.mul (.pow (.atom 0) 6) faceH0b)

set_option maxHeartbeats 370000000 in
theorem certH0b : check0b 5 3 (runCode remH0b) = true := by decide +kernel

noncomputable def polH0b {F : Type} [Field F] (b x y z : F) : F :=
  ((374:ℕ):F)*b^4*x +
    ((912:ℕ):F)*b^3*x^2 +
    ((550:ℕ):F)*b^2*x^3 +
    ((560:ℕ):F)*b^2*x*y +
    ((237:ℕ):F)*b^3*y +
    ((81:ℕ):F)*b*x^4 +
    ((243:ℕ):F)*b*x^2*y +
    ((44:ℕ):F)*b^2*z +
    ((68:ℕ):F)*b*x*z +
    ((24:ℕ):F)*x^2*z +
    ((11:ℕ):F)*b^5 +
    ((24:ℕ):F)*x*y^2 +
    ((44:ℕ):F)*b*y^2

theorem redH0b {F : Type} [Field F] {O : ValuationSubring F} {b x y z : F}
    {B X Y Z : ResidueField O} (rb : Reduces O b B) (rx : Reduces O x X)
    (ry : Reduces O y Y) (rz : Reduces O z Z) :
    Reduces O (polH0b b x y z) (polH0b B X Y Z) := by
  have nat (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  exact (((((((((((((((nat 374).mul (rb.pow 4)).mul rx).add
    (((nat 912).mul (rb.pow 3)).mul (rx.pow 2))).add
    (((nat 550).mul (rb.pow 2)).mul (rx.pow 3))).add
    ((((nat 560).mul (rb.pow 2)).mul rx).mul ry)).add
    (((nat 237).mul (rb.pow 3)).mul ry)).add
    (((nat 81).mul rb).mul (rx.pow 4))).add
    ((((nat 243).mul rb).mul (rx.pow 2)).mul ry)).add
    (((nat 44).mul (rb.pow 2)).mul rz)).add
    ((((nat 68).mul rb).mul rx).mul rz)).add
    (((nat 24).mul (rx.pow 2)).mul rz)).add
    ((nat 11).mul (rb.pow 5))).add
    (((nat 24).mul rx).mul (ry.pow 2))).add
    (((nat 44).mul rb).mul (ry.pow 2)))

noncomputable def rawH0b {F : Type} [Field F] (a w x y z : F) : F :=
  ((374:ℕ):F)*a^4*w^6*x +
    ((912:ℕ):F)*a^3*w^4*x^2 +
    ((550:ℕ):F)*a^2*w^2*x^3 +
    ((560:ℕ):F)*a^2*w^3*x*y +
    ((237:ℕ):F)*a^3*w^5*y +
    ((81:ℕ):F)*a*x^4 +
    ((243:ℕ):F)*a*w*x^2*y +
    ((44:ℕ):F)*a^2*w^4*z +
    ((68:ℕ):F)*a*w^2*x*z +
    ((24:ℕ):F)*x^2*z +
    ((11:ℕ):F)*a^5*w^8 +
    ((24:ℕ):F)*x*y^2 +
    ((44:ℕ):F)*a*w^2*y^2

theorem scaleH0b {F : Type} [Field F] (a t w x y z : F) (nw : w ≠ 0) :
    t^5 * w⁻¹^3 * rawH0b a w x y z = polH0b (a*(t*w)) (t*x/w) (t^2*y/w) (t^3*z/w) := by
  unfold rawH0b polH0b
  simp only [mul_add]
  repeat' apply congrArg₂ (· + ·)
  all_goals field_simp [nw] <;> ring

end QSR.Integration.Ord.AxisField.Lower
