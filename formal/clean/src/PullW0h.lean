import ExpandW0h
import ElimW0h
import LemmaW0h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 130000000
set_option maxRecDepth 74000

theorem pull0h (x : K) (tr : Transcendental ℂ x)
    (r p q m c : ℝ) (hp : 0 < p) (sign : m=0 → rise0h r p ≤ 0)
    (row : let R := realInclusion
           raw0h x (R m) (R (cut0h r)) (R (1-q)) (R (rise0h r p))
             (R (u0h r p q)) (R (e0h r q)) (R (b0h r p q)) (R c)=0) : False := by
  let R := realInclusion
  let L := cut0h r
  let H := 1-q
  let d := rise0h r p
  let u := u0h r p q
  let e := e0h r q
  let b := b0h r p q
  have z : cf12W0h m L H d u e b c=0 := by
    dsimp only [cf12W0h,H,d,u,e,rise0h,u0h,e0h]
    ring
  have zz : cf12W0h (R m) (R L) (R H) (R d) (R u) (R e) (R b) (R c) = 0 := by
    have a := congrArg R z
    simp only [cf12W0h,map_mul,map_add,map_sub,map_ofNat,map_neg,map_zero] at a
    exact a
  change raw0h x (R m) (R L) (R H) (R d) (R u) (R e) (R b) (R c) = 0 at row
  rw [expand0h,zz,mul_zero,add_zero] at row
  have z₀ := hcoeff0h x tr
    (cf0W0h m L H d u e b c) (cf1W0h m L H d u e b c) (cf2W0h m L H d u e b c)
    (cf3W0h m L H d u e b c) (cf4W0h m L H d u e b c) (cf5W0h m L H d u e b c)
    (cf6W0h m L H d u e b c) (cf7W0h m L H d u e b c) (cf8W0h m L H d u e b c)
    (cf9W0h m L H d u e b c) (cf10W0h m L H d u e b c) (cf11W0h m L H d u e b c)
    (by
      simp only [cf0W0h,cf1W0h,cf2W0h,cf3W0h,cf4W0h,cf5W0h,cf6W0h,cf7W0h,cf8W0h,
        cf9W0h,cf10W0h,cf11W0h,map_mul,map_ofNat,map_add,map_sub,map_neg,map_pow]
      exact row)
  obtain ⟨t,a,j,b₀,c₀,i⟩ := z₀
  exact eliminate0h r p q m c hp sign t a j b₀ c₀ i

end QSR.Integration.Ord.AxisField.Lower
