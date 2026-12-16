import NearW1f
import ResponseW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 190000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {a b k j u C y z t y' z' t' : K}

theorem transportW1f (co : ConstantsIn O) (ma : a∈O) (mb : b∈O) (mk : k∈O) (mj : j∈O)
    (mu : u∈O) (mc : C∈O) (py : NearW1f O y y') (pz : NearW1f O z z') (pt : NearW1f O t t') :
    NearW1f O (lf1 a b k j u C y z) (lf1 a b k j u C y' z') ∧
    NearW1f O (Sf1 a b k j u C y z t) (Sf1 a b k j u C y' z' t') := by
  have pa := NearW1f.same ma
  have pb := NearW1f.same mb
  have pk := NearW1f.same mk
  have pj := NearW1f.same mj
  have pu := NearW1f.same mu
  have pC := NearW1f.same mc
  have one := NearW1f.same O.one_mem
  have n2 : NearW1f O 2 2 := NearW1f.same (natCast_mem O.toSubring 2)
  have n3 : NearW1f O 3 3 := NearW1f.same (natCast_mem O.toSubring 3)
  have n4 : NearW1f O 4 4 := NearW1f.same (natCast_mem O.toSubring 4)
  have n9 : NearW1f O 9 9 := NearW1f.same (natCast_mem O.toSubring 9)
  have n11 : NearW1f O 11 11 := NearW1f.same (natCast_mem O.toSubring 11)
  have n12 : NearW1f O 12 12 := NearW1f.same (natCast_mem O.toSubring 12)
  have n15 : NearW1f O 15 15 := NearW1f.same (natCast_mem O.toSubring 15)
  have n16 : NearW1f O 16 16 := NearW1f.same (natCast_mem O.toSubring 16)
  have n18 : NearW1f O 18 18 := NearW1f.same (natCast_mem O.toSubring 18)
  have n21 : NearW1f O 21 21 := NearW1f.same (natCast_mem O.toSubring 21)
  have n24 : NearW1f O 24 24 := NearW1f.same (natCast_mem O.toSubring 24)
  have n30 : NearW1f O 30 30 := NearW1f.same (natCast_mem O.toSubring 30)
  have n33 : NearW1f O 33 33 := NearW1f.same (natCast_mem O.toSubring 33)
  have n34 : NearW1f O 34 34 := NearW1f.same (natCast_mem O.toSubring 34)
  have n36 : NearW1f O 36 36 := NearW1f.same (natCast_mem O.toSubring 36)
  have n39 : NearW1f O 39 39 := NearW1f.same (natCast_mem O.toSubring 39)
  have n48 : NearW1f O 48 48 := NearW1f.same (natCast_mem O.toSubring 48)
  have n54 : NearW1f O 54 54 := NearW1f.same (natCast_mem O.toSubring 54)
  have n63 : NearW1f O 63 63 := NearW1f.same (natCast_mem O.toSubring 63)
  have n70 : NearW1f O 70 70 := NearW1f.same (natCast_mem O.toSubring 70)
  have n72 : NearW1f O 72 72 := NearW1f.same (natCast_mem O.toSubring 72)
  have n78 : NearW1f O 78 78 := NearW1f.same (natCast_mem O.toSubring 78)
  have n81 : NearW1f O 81 81 := NearW1f.same (natCast_mem O.toSubring 81)
  have n82 : NearW1f O 82 82 := NearW1f.same (natCast_mem O.toSubring 82)
  have n88 : NearW1f O 88 88 := NearW1f.same (natCast_mem O.toSubring 88)
  have n94 : NearW1f O 94 94 := NearW1f.same (natCast_mem O.toSubring 94)
  have n96 : NearW1f O 96 96 := NearW1f.same (natCast_mem O.toSubring 96)
  have n105 : NearW1f O 105 105 := NearW1f.same (natCast_mem O.toSubring 105)
  have n108 : NearW1f O 108 108 := NearW1f.same (natCast_mem O.toSubring 108)
  have n120 : NearW1f O 120 120 := NearW1f.same (natCast_mem O.toSubring 120)
  have n144 : NearW1f O 144 144 := NearW1f.same (natCast_mem O.toSubring 144)
  have n192 : NearW1f O 192 192 := NearW1f.same (natCast_mem O.toSubring 192)
  have n228 : NearW1f O 228 228 := NearW1f.same (natCast_mem O.toSubring 228)
  have n249 : NearW1f O 249 249 := NearW1f.same (natCast_mem O.toSubring 249)
  have n252 : NearW1f O 252 252 := NearW1f.same (natCast_mem O.toSubring 252)
  have n278 : NearW1f O 278 278 := NearW1f.same (natCast_mem O.toSubring 278)
  have n280 : NearW1f O 280 280 := NearW1f.same (natCast_mem O.toSubring 280)
  have n304 : NearW1f O 304 304 := NearW1f.same (natCast_mem O.toSubring 304)
  have n369 : NearW1f O 369 369 := NearW1f.same (natCast_mem O.toSubring 369)
  have n396 : NearW1f O 396 396 := NearW1f.same (natCast_mem O.toSubring 396)
  have n432 : NearW1f O 432 432 := NearW1f.same (natCast_mem O.toSubring 432)
  have n468 : NearW1f O 468 468 := NearW1f.same (natCast_mem O.toSubring 468)
  have n2944 : NearW1f O 2944 2944 := NearW1f.same (natCast_mem O.toSubring 2944)
  have n2960 : NearW1f O 2960 2960 := NearW1f.same (natCast_mem O.toSubring 2960)
  have i2 : (2:K)⁻¹∈O := by simpa only [map_inv₀,map_ofNat] using co (2:ℂ)⁻¹
  have i4 : (4:K)⁻¹∈O := by simpa only [map_inv₀,map_ofNat] using co (4:ℂ)⁻¹
  have i8 : (8:K)⁻¹∈O := by simpa only [map_inv₀,map_ofNat] using co (8:ℂ)⁻¹
  have i32 : (32:K)⁻¹∈O := by simpa only [map_inv₀,map_ofNat] using co (32:ℂ)⁻¹
  have nv : NearW1f O (vf1 u C y) (vf1 u C y') :=
    ((((pC.mul (pu.pow 3)).div i4).add (pC.mul pu)).add (pu.mul (py.sub n3)))
  have nw : NearW1f O (wf1 u C y z) (wf1 u C y' z') :=
    ((((((((n3.neg).mul pC).mul (pu.pow 5)).div i4).add ((pC.mul (pu.pow 3)).mul (((n3.mul py).div i4).sub (n21.div i4)))).add ((pC.mul pu).mul ((n3.mul py).sub n9))).sub ((n3.mul (pu.pow 5)).div i8)).add (pu.mul ((((n9.neg).mul py).add pz).add n18)))
  have nr : NearW1f O (rf1 u C y z t) (rf1 u C y' z' t') :=
    ((((((((((n105.mul pC).mul (pu.pow 7)).div i32).add ((pC.mul (pu.pow 5)).mul ((n249.div i8).sub ((n9.mul py).div i2)))).add ((pC.mul (pu.pow 3)).mul (((((n3.mul (py.pow 2)).div i4).sub ((n63.mul py).div i2)).add pz).add (n369.div i4)))).add ((pC.mul pu).mul ((((n3.mul (py.pow 2)).sub (n54.mul py)).add (n4.mul pz)).add n81))).add ((n15.mul (pu.pow 7)).div i8)).add ((pu.pow 5).mul ((n33.div i4).sub ((n9.mul py).div i4)))).sub (n30.mul (pu.pow 3))).add (pu.mul ((((pt.sub (n9.mul (py.pow 2))).add (n108.mul py)).sub (n12.mul pz)).sub n192)))
  have nl : NearW1f O (lf1 a b k j u C y z) (lf1 a b k j u C y' z') :=
    ((((((((((((((((((((((n24.mul nv).mul pa).mul (pj.pow 2)).mul (pk.pow 4)).mul one).add (((((n34.mul nv).mul pa).mul pj).mul (pk.pow 2)).mul pu)).sub (((n4.mul nv).mul pa).mul one)).add ((((n24.mul nv).mul pb).mul (pk.pow 4)).mul one)).add ((((n4.mul nw).mul pa).mul (pj.pow 2)).mul (pk.pow 4))).sub ((n4.mul nw).mul pa)).add (((n4.mul nw).mul pb).mul (pk.pow 4))).add (((((n16.mul pa).mul (pj.pow 2)).mul (pk.pow 4)).mul pu).mul (one.pow 2))).add (((((n16.mul pa).mul (pj.pow 2)).mul (pk.pow 4)).mul pu).mul py)).add (((((n70.mul pa).mul pj).mul (pk.pow 2)).mul (pu.pow 2)).mul one)).sub ((((n96.mul pa).mul pj).mul (pk.pow 2)).mul (one.pow 3))).add (((((n120.mul pa).mul pj).mul (pk.pow 2)).mul one).mul py)).sub ((((n16.mul pa).mul pj).mul (pk.pow 2)).mul pz)).add ((n11.mul pa).mul (pu.pow 3))).add (((n88.mul pa).mul pu).mul (one.pow 2))).sub (((n36.mul pa).mul pu).mul py)).add ((((n16.mul pb).mul (pk.pow 4)).mul pu).mul (one.pow 2))).add ((((n16.mul pb).mul (pk.pow 4)).mul pu).mul py))
  exact ⟨nl,((((((((pa.pow 2).mul (pj.pow 2)).add (pa.mul pb)).mul (pk.pow 4)).mul ((((((n24.neg).mul pt).add (n72.mul (py.pow 2))).add ((n432.mul py).mul (one.pow 2))).add ((n48.mul pz).mul one)).sub (n144.mul (one.pow 4)))).add ((((pa.pow 2).mul pj).mul (pk.pow 2)).mul ((((((((((n24.neg).mul nr).sub ((n78.mul (pu.pow 3)).mul one)).sub ((n39.mul (pu.pow 2)).mul nv)).sub (((n228.mul pu).mul py).mul one)).add ((n12.mul pu).mul pz)).add ((n192.mul pu).mul (one.pow 3))).sub ((n144.mul nv).mul py)).sub ((n468.mul nv).mul (one.pow 2))).sub ((n252.mul nw).mul one)))).add ((pa.pow 2).mul (((((((((((n24.mul pt).sub (n15.mul (pu.pow 4))).add ((n278.mul (pu.pow 2)).mul py)).add ((n2.mul (pu.pow 2)).mul (one.pow 2))).add (((n396.mul pu).mul nv).mul one)).add ((n82.mul pu).mul nw)).add (n94.mul (nv.pow 2))).add (n304.mul (py.pow 2))).sub ((n2944.mul py).mul (one.pow 2))).add ((n280.mul pz).mul one)).add (n2960.mul (one.pow 4))))).sub (((((n9.div i2).mul pa).mul pu).mul pC).mul nl))⟩

end QSR.Integration.Ord.AxisField.Lower
