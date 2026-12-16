import Project90
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {y u : F} {p : ResidueField O}

noncomputable def cd90 (Y ν : F) : F :=
  (1+((2*(Y^2))+((-2)*(Y*ν))))/2

theorem cd_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cd90 y u) (1/2) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := ((num 1).add (((num 2).mul (hy.pow 2)).add (((num 2).neg).mul (hy.mul hν)))).div (num 2) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cd90
  convert h using 1
  ring

noncomputable def cf90 (Y ν : F) : F :=
  ((1+((-4)*(ν^2)))+(((-2)*(Y^2))+(6*(Y*ν))))/4

theorem cf_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cf90 y u) (1/4-p^2) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := (((num 1).add (((num 4).neg).mul (hν.pow 2))).add ((((num 2).neg).mul (hy.pow 2)).add ((num 6).mul (hy.mul hν)))).div (num 4) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cf90
  convert h using 1
  ring

noncomputable def cz90 (Y ν : F) : F :=
  (((1+((-4)*(Y^4)))+((8*(ν^2))+(12*(Y^2))))+((((-20)*(Y*ν))+((-20)*((Y^2)*(ν^2))))+((8*(Y*(ν^3)))+(16*(ν*(Y^3))))))/8

theorem cz_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cz90 y u) (p^2+1/8) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := ((((num 1).add (((num 4).neg).mul (hy.pow 4))).add (((num 8).mul (hν.pow 2)).add ((num 12).mul (hy.pow 2)))).add (((((num 20).neg).mul (hy.mul hν)).add (((num 20).neg).mul ((hy.pow 2).mul (hν.pow 2)))).add (((num 8).mul (hy.mul (hν.pow 3))).add ((num 16).mul (hν.mul (hy.pow 3)))))).div (num 8) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cz90
  convert h using 1
  ring

noncomputable def cM90 (Y ν : F) : F :=
  (((1+((-32)*(ν^2)))+(((-28)*(Y^2))+(16*(ν^4))))+(((76*(Y^4))+((-240)*(ν*(Y^3))))+(((-120)*(Y*(ν^3)))+((60*(Y*ν))+(268*((Y^2)*(ν^2)))))))/16

theorem cM_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cM90 y u) (p^4-2*p^2+1/16) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := ((((num 1).add (((num 32).neg).mul (hν.pow 2))).add ((((num 28).neg).mul (hy.pow 2)).add ((num 16).mul (hν.pow 4)))).add ((((num 76).mul (hy.pow 4)).add (((num 240).neg).mul (hν.mul (hy.pow 3)))).add ((((num 120).neg).mul (hy.mul (hν.pow 3))).add (((num 60).mul (hy.mul hν)).add ((num 268).mul ((hy.pow 2).mul (hν.pow 2))))))).div (num 16) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cM90
  convert h using 1
  ring

noncomputable def cL90 (Y ν : F) : F :=
  (((1+(((-700)*(Y^4))+((-224)*(ν^4))))+(((88*(ν^2))+(94*(Y^2)))+((152*(Y^6))+((-2796)*((Y^2)*(ν^2))))))+(((((-776)*((Y^3)*(ν^3)))+((-632)*(ν*(Y^5))))+(((-182)*(Y*ν))+((-32)*(Y*(ν^5)))))+(((272*((Y^2)*(ν^4)))+(1016*((Y^4)*(ν^2))))+((1384*(Y*(ν^3)))+(2336*(ν*(Y^3)))))))/32

theorem cL_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cL90 y u) (-7*p^4+11*p^2/4+1/32) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := ((((num 1).add ((((num 700).neg).mul (hy.pow 4)).add (((num 224).neg).mul (hν.pow 4)))).add ((((num 88).mul (hν.pow 2)).add ((num 94).mul (hy.pow 2))).add (((num 152).mul (hy.pow 6)).add (((num 2796).neg).mul ((hy.pow 2).mul (hν.pow 2)))))).add ((((((num 776).neg).mul ((hy.pow 3).mul (hν.pow 3))).add (((num 632).neg).mul (hν.mul (hy.pow 5)))).add ((((num 182).neg).mul (hy.mul hν)).add (((num 32).neg).mul (hy.mul (hν.pow 5))))).add ((((num 272).mul ((hy.pow 2).mul (hν.pow 4))).add ((num 1016).mul ((hy.pow 4).mul (hν.pow 2)))).add (((num 1384).mul (hy.mul (hν.pow 3))).add ((num 2336).mul (hν.mul (hy.pow 3))))))).div (num 32) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cL90
  convert h using 1
  ring

noncomputable def cU90 (Y ν : F) : F :=
  ((((1+((-4472)*(Y^6)))+(((-276)*(ν^2))+((-270)*(Y^2))))+((((-64)*(ν^6))+(2544*(ν^4)))+((5652*(Y^4))+((-33960)*((Y^4)*(ν^2))))))+(((((-19488)*(ν*(Y^3)))+((-13272)*(Y*(ν^3))))+(((-11904)*((Y^2)*(ν^4)))+(546*(Y*ν))))+(((2016*(Y*(ν^5)))+(19656*(ν*(Y^5))))+((24564*((Y^2)*(ν^2)))+(28728*((Y^3)*(ν^3)))))))/64

theorem cU_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cU90 y u) (-p^6+159*p^4/4-69*p^2/16+1/64) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := (((((num 1).add (((num 4472).neg).mul (hy.pow 6))).add ((((num 276).neg).mul (hν.pow 2)).add (((num 270).neg).mul (hy.pow 2)))).add (((((num 64).neg).mul (hν.pow 6)).add ((num 2544).mul (hν.pow 4))).add (((num 5652).mul (hy.pow 4)).add (((num 33960).neg).mul ((hy.pow 4).mul (hν.pow 2)))))).add ((((((num 19488).neg).mul (hν.mul (hy.pow 3))).add (((num 13272).neg).mul (hy.mul (hν.pow 3)))).add ((((num 11904).neg).mul ((hy.pow 2).mul (hν.pow 4))).add ((num 546).mul (hy.mul hν)))).add ((((num 2016).mul (hy.mul (hν.pow 5))).add ((num 19656).mul (hν.mul (hy.pow 5)))).add (((num 24564).mul ((hy.pow 2).mul (hν.pow 2))).add ((num 28728).mul ((hy.pow 3).mul (hν.pow 3))))))).div (num 64) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cU90
  convert h using 1
  ring

noncomputable def cq90 (Y ν : F) : F :=
  ((((-3)*ν)+((-2)*(Y^3)))+((4*Y)+(((-1)*(Y*(ν^2)))+(3*(ν*(Y^2))))))/1

theorem cq_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cq90 y u) (-3*p) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := (((((num 3).neg).mul hν).add (((num 2).neg).mul (hy.pow 3))).add (((num 4).mul hy).add ((((num 1).neg).mul (hy.mul (hν.pow 2))).add ((num 3).mul (hν.mul (hy.pow 2)))))).div (num 1) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cq90
  convert h using 1
  ring

noncomputable def cr90 (Y ν : F) : F :=
  ((((-1)*(ν^3))+(((-8)*Y)+(7*ν)))+((16*(Y^3))+(((-29)*(ν*(Y^2)))+(14*(Y*(ν^2))))))/1

theorem cr_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cr90 y u) (-p^3+7*p) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := (((((num 1).neg).mul (hν.pow 3)).add ((((num 8).neg).mul hy).add ((num 7).mul hν))).add (((num 16).mul (hy.pow 3)).add ((((num 29).neg).mul (hν.mul (hy.pow 2))).add ((num 14).mul (hy.mul (hν.pow 2)))))).div (num 1) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cr90
  convert h using 1
  ring

noncomputable def cN90 (Y ν : F) : F :=
  (((((-88)*(Y^3))+((-15)*ν))+((15*(ν^3))+((16*Y)+(16*(Y^5)))))+(((Y*(ν^4))+(((-107)*(Y*(ν^2)))+((-45)*(ν*(Y^4)))))+(((-15)*((Y^2)*(ν^3)))+((43*((Y^3)*(ν^2)))+(180*(ν*(Y^2)))))))/1

theorem cN_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cN90 y u) (15*p^3-15*p) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := ((((((num 88).neg).mul (hy.pow 3)).add (((num 15).neg).mul hν)).add (((num 15).mul (hν.pow 3)).add (((num 16).mul hy).add ((num 16).mul (hy.pow 5))))).add (((hy.mul (hν.pow 4)).add ((((num 107).neg).mul (hy.mul (hν.pow 2))).add (((num 45).neg).mul (hν.mul (hy.pow 4))))).add ((((num 15).neg).mul ((hy.pow 2).mul (hν.pow 3))).add (((num 43).mul ((hy.pow 3).mul (hν.pow 2))).add ((num 180).mul (hν.mul (hy.pow 2))))))).div (num 1) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cN90
  convert h using 1
  ring

noncomputable def cT90 (Y ν : F) : F :=
  ((((ν^5)+(((-272)*(Y^5))+((-122)*(ν^3))))+(((-32)*Y)+((31*ν)+(416*(Y^3)))))+((((-928)*(ν*(Y^2)))+(((-926)*((Y^3)*(ν^2)))+((-62)*(Y*(ν^4)))))+((418*((Y^2)*(ν^3)))+((634*(Y*(ν^2)))+(841*(ν*(Y^4)))))))/1

theorem cT_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cT90 y u) (p^5-122*p^3+31*p) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := ((((hν.pow 5).add ((((num 272).neg).mul (hy.pow 5)).add (((num 122).neg).mul (hν.pow 3)))).add ((((num 32).neg).mul hy).add (((num 31).mul hν).add ((num 416).mul (hy.pow 3))))).add (((((num 928).neg).mul (hν.mul (hy.pow 2))).add ((((num 926).neg).mul ((hy.pow 3).mul (hν.pow 2))).add (((num 62).neg).mul (hy.mul (hν.pow 4))))).add (((num 418).mul ((hy.pow 2).mul (hν.pow 3))).add (((num 634).mul (hy.mul (hν.pow 2))).add ((num 841).mul (hν.mul (hy.pow 4))))))).div (num 1) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cT90
  convert h using 1
  ring

noncomputable def cV90 (Y ν : F) : F :=
  ((((((-1824)*(Y^3))+((-272)*(Y^7)))+(((-63)*ν)+((-63)*(ν^5))))+(((64*Y)+(756*(ν^3)))+((2880*(Y^5))+(((-1)*(Y*(ν^6)))+((-9597)*(ν*(Y^4)))))))+(((((-6300)*((Y^2)*(ν^3)))+((-3279)*(Y*(ν^2))))+(((-1767)*((Y^5)*(ν^2)))+(((-480)*((Y^3)*(ν^4)))+(63*((Y^2)*(ν^5))))))+(((1113*(ν*(Y^6)))+(1326*(Y*(ν^4))))+((1344*((Y^4)*(ν^3)))+((4347*(ν*(Y^2)))+(11754*((Y^3)*(ν^2))))))))/1

theorem cV_red90 [CharZero (ResidueField O)]
    (hy : Reduces O y 0) (hν : Reduces O u p) :
    Reduces O (cV90 y u) (-63*p^5+756*p^3-63*p) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have h := (((((((num 1824).neg).mul (hy.pow 3)).add (((num 272).neg).mul (hy.pow 7))).add ((((num 63).neg).mul hν).add (((num 63).neg).mul (hν.pow 5)))).add ((((num 64).mul hy).add ((num 756).mul (hν.pow 3))).add (((num 2880).mul (hy.pow 5)).add ((((num 1).neg).mul (hy.mul (hν.pow 6))).add (((num 9597).neg).mul (hν.mul (hy.pow 4))))))).add ((((((num 6300).neg).mul ((hy.pow 2).mul (hν.pow 3))).add (((num 3279).neg).mul (hy.mul (hν.pow 2)))).add ((((num 1767).neg).mul ((hy.pow 5).mul (hν.pow 2))).add ((((num 480).neg).mul ((hy.pow 3).mul (hν.pow 4))).add ((num 63).mul ((hy.pow 2).mul (hν.pow 5)))))).add ((((num 1113).mul (hν.mul (hy.pow 6))).add ((num 1326).mul (hy.mul (hν.pow 4)))).add (((num 1344).mul ((hy.pow 4).mul (hν.pow 3))).add (((num 4347).mul (hν.mul (hy.pow 2))).add ((num 11754).mul ((hy.pow 3).mul (hν.pow 2)))))))).div (num 1) (by norm_num)
  simp only [Nat.cast_ofNat,Nat.cast_one] at h
  unfold cV90
  convert h using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
