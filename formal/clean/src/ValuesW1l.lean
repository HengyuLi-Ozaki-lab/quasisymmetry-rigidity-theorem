import RuleW1l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l : K} {X Y Z : ResidueField O}

theorem val0W1l (hx : Reduces O x X) (hy : Reduces O y Y) (hz : Reduces O z Z) :
    Reduces O (face0W1l x y z) (face0W1l X Y Z) := by
  have nc (n : ℕ) : Reduces O (n:K) (n:ResidueField O) :=
    ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have a := (((((((nc 480).mul (hx.pow 4)).add ((((nc 1680).mul (hx.pow 3)).mul (hy.pow 1)).neg)).add (((nc 3548).mul (hx.pow 2)).mul (hy.pow 2))).add ((((nc 3529).mul (hx.pow 1)).mul (hy.pow 3)).neg)).add ((nc 1688).mul (hy.pow 4))).add (((nc 10).mul (hz.pow 1)).neg))
  simp only [Nat.cast_ofNat] at a
  unfold face0W1l
  convert a using 1 <;> ring

theorem scale0W1l (n : l≠0) :
    face0W1l x y z/l^4=face0W1l (x/l) (y/l) (z/l^4) := by
  unfold face0W1l
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem val1W1l (hx : Reduces O x X) (hy : Reduces O y Y) (hz : Reduces O z Z) :
    Reduces O (face1W1l x y z) (face1W1l X Y Z) := by
  have nc (n : ℕ) : Reduces O (n:K) (n:ResidueField O) :=
    ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have a := (((((((((nc 11520).mul (hx.pow 5)).add ((((nc 50400).mul (hx.pow 4)).mul (hy.pow 1)).neg)).add (((nc 126640).mul (hx.pow 3)).mul (hy.pow 2))).add ((((nc 174802).mul (hx.pow 2)).mul (hy.pow 3)).neg)).add (((nc 140240).mul (hx.pow 1)).mul (hy.pow 4))).add ((((nc 60).mul (hx.pow 1)).mul (hz.pow 1)).neg)).add (((nc 48488).mul (hy.pow 5)).neg)).add ((((nc 16).mul (hy.pow 1)).mul (hz.pow 1)).neg))
  simp only [Nat.cast_ofNat] at a
  unfold face1W1l
  convert a using 1 <;> ring

theorem scale1W1l (n : l≠0) :
    face1W1l x y z/l^5=face1W1l (x/l) (y/l) (z/l^4) := by
  unfold face1W1l
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem val2W1l (hx : Reduces O x X) (hy : Reduces O y Y) (hz : Reduces O z Z) :
    Reduces O (face2W1l x y z) (face2W1l X Y Z) := by
  have nc (n : ℕ) : Reduces O (n:K) (n:ResidueField O) :=
    ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have a := (((((((((((nc 345600).mul (hx.pow 6)).add ((((nc 1814400).mul (hx.pow 5)).mul (hy.pow 1)).neg)).add (((nc 5315840).mul (hx.pow 4)).mul (hy.pow 2))).add ((((nc 9227328).mul (hx.pow 3)).mul (hy.pow 3)).neg)).add (((nc 10145086).mul (hx.pow 2)).mul (hy.pow 4))).add ((((nc 720).mul (hx.pow 2)).mul (hz.pow 1)).neg)).add ((((nc 6431152).mul (hx.pow 1)).mul (hy.pow 5)).neg)).add ((((nc 60).mul (hx.pow 1)).mul (hy.pow 1)).mul (hz.pow 1))).add ((nc 1849240).mul (hy.pow 6))).add ((((nc 312).mul (hy.pow 2)).mul (hz.pow 1)).neg))
  simp only [Nat.cast_ofNat] at a
  unfold face2W1l
  convert a using 1 <;> ring

theorem scale2W1l (n : l≠0) :
    face2W1l x y z/l^6=face2W1l (x/l) (y/l) (z/l^4) := by
  unfold face2W1l
  simp only [div_eq_mul_inv,← inv_pow]
  ring

end QSR.Integration.Ord.AxisField.Lower
