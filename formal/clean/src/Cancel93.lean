import Correct93
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 250000000
set_option maxRecDepth 50000

noncomputable def quotient93G0 {F : Type} [Field F] (Y ν : F) : F := ((48+((-24)*(Y^4)))+((24*(Y^2))+((24*(Y*ν))+(24*(ν*(Y^3))))))
theorem qred93G0 {F : Type} [Field F] {O : ValuationSubring F}
    [CharZero (ResidueField O)] {y v : F} {p : ResidueField O}
    (hy : Reduces O y 0) (hν : Reduces O v p) :
    Reduces O (quotient93G0 y v) (48) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := (((num 48).add (((num 24).neg).mul (hy.pow 4))).add (((num 24).mul (hy.pow 2)).add (((num 24).mul (hy.mul hν)).add ((num 24).mul (hν.mul (hy.pow 3))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold quotient93G0
  convert h using 1
  ring

theorem cancel93G0 {F : Type} [Field F] [CharZero F] (ν xa xw xY xZ xR xD xl : F) :
    form93G0 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) 0 xa xw xY xZ xR xD xl = (ν^2-(1+xY^2)/2)*quotient93G0 xY ν := by
  unfold quotient93G0 form93G0 cd90 cf90 cz90 cq90 cr90
  ring

noncomputable def quotient93G1 {F : Type} [Field F] (Y ν : F) : F := (((48*(ν^2))+((288*(Y^2))+(288*(Y^4))))+(((-336)*(Y*ν))+(((-336)*(ν*(Y^3)))+(48*((Y^2)*(ν^2))))))
theorem qred93G1 {F : Type} [Field F] {O : ValuationSubring F}
    [CharZero (ResidueField O)] {y v : F} {p : ResidueField O}
    (hy : Reduces O y 0) (hν : Reduces O v p) :
    Reduces O (quotient93G1 y v) (48*p^2) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := ((((num 48).mul (hν.pow 2)).add (((num 288).mul (hy.pow 2)).add ((num 288).mul (hy.pow 4)))).add ((((num 336).neg).mul (hy.mul hν)).add ((((num 336).neg).mul (hν.mul (hy.pow 3))).add ((num 48).mul ((hy.pow 2).mul (hν.pow 2))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold quotient93G1
  convert h using 1
  ring

theorem cancel93G1 {F : Type} [Field F] [CharZero F] (ν xa xw xY xZ xR xD xl : F) :
    form93G1 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) 0 xa xw xY xZ xR xD xl = (ν^2-(1+xY^2)/2)*quotient93G1 xY ν := by
  unfold quotient93G1 form93G1 cd90 cf90 cz90 cM90 cq90 cr90 cN90
  ring

noncomputable def quotient93G2 {F : Type} [Field F] (Y ν : F) : F := (((((-288)*(Y^2))+((-168)*(ν^2)))+(((-144)*(Y^4))+((144*(Y^6))+((-312)*(ν*(Y^5))))))+((((-24)*(Y*(ν^3)))+(((-24)*((Y^3)*(ν^3)))+(24*((Y^2)*(ν^2)))))+((144*(ν*(Y^3)))+((192*((Y^4)*(ν^2)))+(456*(Y*ν))))))
theorem qred93G2 {F : Type} [Field F] {O : ValuationSubring F}
    [CharZero (ResidueField O)] {y v : F} {p : ResidueField O}
    (hy : Reduces O y 0) (hν : Reduces O v p) :
    Reduces O (quotient93G2 y v) (-168*p^2) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := ((((((num 288).neg).mul (hy.pow 2)).add (((num 168).neg).mul (hν.pow 2))).add ((((num 144).neg).mul (hy.pow 4)).add (((num 144).mul (hy.pow 6)).add (((num 312).neg).mul (hν.mul (hy.pow 5)))))).add (((((num 24).neg).mul (hy.mul (hν.pow 3))).add ((((num 24).neg).mul ((hy.pow 3).mul (hν.pow 3))).add ((num 24).mul ((hy.pow 2).mul (hν.pow 2))))).add (((num 144).mul (hν.mul (hy.pow 3))).add (((num 192).mul ((hy.pow 4).mul (hν.pow 2))).add ((num 456).mul (hy.mul hν))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold quotient93G2
  convert h using 1
  ring

theorem cancel93G2 {F : Type} [Field F] [CharZero F] (ν xa xw xY xZ xR xD xp8 xl : F) :
    form93G2 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (cL90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) (cT90 xY ν) 0 xa xw xY xZ xR xD xp8 xl = (ν^2-(1+xY^2)/2)*quotient93G2 xY ν := by
  unfold quotient93G2 form93G2 cd90 cf90 cz90 cM90 cL90 cq90 cr90 cN90 cT90
  ring

noncomputable def quotient93G3 {F : Type} [Field F] (Y ν : F) : F := (((((-2304)*(Y^6))+(((-1152)*(Y^4))+((-48)*(ν^4))))+((912*(ν^2))+((1152*(Y^2))+((-5136)*((Y^4)*(ν^2))))))+((((-4224)*((Y^2)*(ν^2)))+(((-2064)*(Y*ν))+((-48)*((Y^2)*(ν^4)))))+(((1488*(Y*(ν^3)))+(1488*((Y^3)*(ν^3))))+((3936*(ν*(Y^3)))+(6000*(ν*(Y^5)))))))
theorem qred93G3 {F : Type} [Field F] {O : ValuationSubring F}
    [CharZero (ResidueField O)] {y v : F} {p : ResidueField O}
    (hy : Reduces O y 0) (hν : Reduces O v p) :
    Reduces O (quotient93G3 y v) (-48*p^4+912*p^2) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := ((((((num 2304).neg).mul (hy.pow 6)).add ((((num 1152).neg).mul (hy.pow 4)).add (((num 48).neg).mul (hν.pow 4)))).add (((num 912).mul (hν.pow 2)).add (((num 1152).mul (hy.pow 2)).add (((num 5136).neg).mul ((hy.pow 4).mul (hν.pow 2)))))).add (((((num 4224).neg).mul ((hy.pow 2).mul (hν.pow 2))).add ((((num 2064).neg).mul (hy.mul hν)).add (((num 48).neg).mul ((hy.pow 2).mul (hν.pow 4))))).add ((((num 1488).mul (hy.mul (hν.pow 3))).add ((num 1488).mul ((hy.pow 3).mul (hν.pow 3)))).add (((num 3936).mul (hν.mul (hy.pow 3))).add ((num 6000).mul (hν.mul (hy.pow 5)))))))
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold quotient93G3
  convert h using 1
  ring

theorem cancel93G3 {F : Type} [Field F] [CharZero F] (ν xa xw xY xZ xR xD xp8 xl : F) :
    form93G3 1 (cd90 xY ν) (cf90 xY ν) (cz90 xY ν) (cM90 xY ν) (cL90 xY ν) (cU90 xY ν) (ν-2*xY) (cq90 xY ν) (cr90 xY ν) (cN90 xY ν) (cT90 xY ν) (cV90 xY ν) 0 xa xw xY xZ xR xD xp8 xl = (ν^2-(1+xY^2)/2)*quotient93G3 xY ν := by
  unfold quotient93G3 form93G3 cd90 cf90 cz90 cM90 cL90 cU90 cq90 cr90 cN90 cT90 cV90
  ring

end QSR.Integration.Ord.AxisField.Lower
