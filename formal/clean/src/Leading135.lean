import Assembly134
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000

noncomputable def init135 : Form65 :=
  let x := Form65.atom 12
  let Z := Form65.atom 13
  .add (.mul (.lit 2) (.mul x x)) (.mul (.mul (.lit 32) x) Z)

noncomputable def last135 : Form65 :=
  let x := Form65.atom 12
  let v := Form65.atom 14
  let Z := Form65.atom 13
  let G := Form65.atom 1
  let q := fun (n m l : ℤ) => Form65.add
    (.add (.mul (.lit n) (.mul x x)) (.mul (.mul (.lit m) v) x))
    (.mul (.lit l) (.mul v v))
  .mul G (.add (.mul x (q 8 (-16) (-8))) (.mul Z (q 252 (-64) (-64))))

theorem leading135 {O : ValuationSubring K} {t y z s : K} {σ : ℕ → K}
    {α β : ResidueField O} (co : ConstantsIn O) (nt : t ≠ 0) (ny : y ≠ 0)
    (gt : σ 1 = t*y) (xy : y*σ 12 = 1) (zy : y^2*σ 13 = z)
    (rv : Reduces O (y*σ 14) (-2)) (rx : Reduces O (y/s) α) (rz : Reduces O (z/s) β)
    (unit : α=1 ∨ β=1) (u : Tiny134 O (s/y^3) (init135.eval σ))
    (v : Tiny134 O (t*s/y^3) (last135.eval σ)) : False := by
  clear ny
  letI : CharZero (ResidueField O) := co.characteristic
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have r8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have r16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have r32 : Reduces O 32 32 := by simpa only [map_ofNat] using co.specialize (32:ℂ)
  have r64 : Reduces O 64 64 := by simpa only [map_ofNat] using co.specialize (64:ℂ)
  have r252 : Reduces O 252 252 := by simpa only [map_ofNat] using co.specialize (252:ℂ)
  change Reduces O ((((2:ℤ):K)*(σ 12*σ 12)+((32:ℤ):K)*σ 12*σ 13)/(s/y^3)) 0 at u
  rw [Int.cast_ofNat,Int.cast_ofNat,div_div_eq_mul_div] at u
  have e : 2*α+32*β=0 := by
    apply ((r2.mul rx).add (r32.mul rz)).unique
    convert u using 1
    rw [← zy]
    linear_combination (-(2*y*(y*σ 12+1)+32*y^2*σ 13)/s)*xy
  change Reduces O ((σ 1*(σ 12*(((8:ℤ):K)*(σ 12*σ 12)+((-16:ℤ):K)*σ 14*σ 12+
    ((-8:ℤ):K)*(σ 14*σ 14))+σ 13*(((252:ℤ):K)*(σ 12*σ 12)+((-64:ℤ):K)*σ 14*σ 12+
      ((-64:ℤ):K)*(σ 14*σ 14))))/(t*s/y^3)) 0 at v
  simp only [Int.cast_neg,Int.cast_ofNat,gt,div_div_eq_mul_div] at v
  rw [mul_assoc t, mul_assoc t, mul_div_mul_left _ _ nt] at v
  have m := (r8.sub (r16.mul rv)).sub (r8.mul (rv.pow 2))
  have n := (r252.sub (r64.mul rv)).sub (r64.mul (rv.pow 2))
  have f : 8*α+124*β=0 := by
    have q := (rx.mul m).add (rz.mul n)
    have d := q.unique (v:=0) (by
      convert v using 1
      rw [← zy]
      linear_combination ((y/s)*(-8*((y*σ 12)^2+y*σ 12+1)+16*(y*σ 14)*(y*σ 12+1)+
        8*(y*σ 14)^2)+(y^2*σ 13/s)*(-252*(y*σ 12+1)+64*(y*σ 14)))*xy)
    linear_combination d
  have bz : β=0 := by linear_combination e-(1/4)*f
  have az : α=0 := by linear_combination (1/2)*e-16*bz
  rcases unit with a|b
  · exact one_ne_zero (a.symm.trans az)
  · exact one_ne_zero (b.symm.trans bz)

end QSR.Integration.Ord.AxisField.Lower
