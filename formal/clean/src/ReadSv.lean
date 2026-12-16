import ScalarSv
import SizeSv
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SieveSv
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc ShearGd
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 550000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

theorem pair_value (f : Origin h O e i κ ι) (r : Remaining)
    {v : ResidueField O} (hv : Reduces O (Vt h i/e) v)
    (hr : Reduces O (e^5*pairAt h r i) 0) :
    rel (putConstant f.co (m.a:ℂ)) (putConstant f.co (m.b:ℂ)) (putConstant f.co (m.lam:ℂ))
      (putConstant f.co (r.p₂ 0:ℂ)) (putConstant f.co (r.p₂ 1:ℂ)) (putConstant f.co (r.p₂ 2:ℂ))
      κ ι v = 0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have xt := ratio f.toLocal f.mv hv
  rw [pair_unfold,pair_resize e i (k h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (ShearGd.Z h i) (Vt h i) (δ (Vt h i)) (δ (δ (Vt h i))) (δ (δ (δ (Vt h i)))) (δ (δ (δ (δ (Vt h i))))) (δ (δ (δ (δ (δ (Vt h i)))))) f.ne] at hr
  have h0 := f.hk
  have h2 := f.co.specialize (m.a:ℂ)
  have h3 := f.co.specialize (m.b:ℂ)
  have h4 := f.co.specialize (m.lam:ℂ)
  have h6 := f.co.specialize (r.p₂ 0:ℂ)
  have h7 := f.co.specialize (r.p₂ 1:ℂ)
  have h8 := f.co.specialize (r.p₂ 2:ℂ)
  have h41 := f.zz
  have h52 := (xt.run f.toLocal 0).value
  have h53 := (xt.run f.toLocal 1).value
  have h54 := (xt.run f.toLocal 2).value
  have h55 := (xt.run f.toLocal 3).value
  have h56 := (xt.run f.toLocal 4).value
  have h57 := (xt.run f.toLocal 5).value
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using f.co.specialize (8:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using f.co.specialize (24:ℂ)
  have n48 : Reduces O 48 48 := by simpa only [map_ofNat] using f.co.specialize (48:ℂ)
  have n60 : Reduces O 60 60 := by simpa only [map_ofNat] using f.co.specialize (60:ℂ)
  have n64 : Reduces O 64 64 := by simpa only [map_ofNat] using f.co.specialize (64:ℂ)
  have n72 : Reduces O 72 72 := by simpa only [map_ofNat] using f.co.specialize (72:ℂ)
  have n96 : Reduces O 96 96 := by simpa only [map_ofNat] using f.co.specialize (96:ℂ)
  have n144 : Reduces O 144 144 := by simpa only [map_ofNat] using f.co.specialize (144:ℂ)
  have n192 : Reduces O 192 192 := by simpa only [map_ofNat] using f.co.specialize (192:ℂ)
  have n212 : Reduces O 212 212 := by simpa only [map_ofNat] using f.co.specialize (212:ℂ)
  have n285 : Reduces O 285 285 := by simpa only [map_ofNat] using f.co.specialize (285:ℂ)
  have n288 : Reduces O 288 288 := by simpa only [map_ofNat] using f.co.specialize (288:ℂ)
  have n341 : Reduces O 341 341 := by simpa only [map_ofNat] using f.co.specialize (341:ℂ)
  have n416 : Reduces O 416 416 := by simpa only [map_ofNat] using f.co.specialize (416:ℂ)
  have n432 : Reduces O 432 432 := by simpa only [map_ofNat] using f.co.specialize (432:ℂ)
  have n570 : Reduces O 570 570 := by simpa only [map_ofNat] using f.co.specialize (570:ℂ)
  have n582 : Reduces O 582 582 := by simpa only [map_ofNat] using f.co.specialize (582:ℂ)
  have n682 : Reduces O 682 682 := by simpa only [map_ofNat] using f.co.specialize (682:ℂ)
  have n864 : Reduces O 864 864 := by simpa only [map_ofNat] using f.co.specialize (864:ℂ)
  have n976 : Reduces O 976 976 := by simpa only [map_ofNat] using f.co.specialize (976:ℂ)
  have n1140 : Reduces O 1140 1140 := by simpa only [map_ofNat] using f.co.specialize (1140:ℂ)
  have n1364 : Reduces O 1364 1364 := by simpa only [map_ofNat] using f.co.specialize (1364:ℂ)
  have n1656 : Reduces O 1656 1656 := by simpa only [map_ofNat] using f.co.specialize (1656:ℂ)
  have n1944 : Reduces O 1944 1944 := by simpa only [map_ofNat] using f.co.specialize (1944:ℂ)
  have n2016 : Reduces O 2016 2016 := by simpa only [map_ofNat] using f.co.specialize (2016:ℂ)
  have n2136 : Reduces O 2136 2136 := by simpa only [map_ofNat] using f.co.specialize (2136:ℂ)
  have n2184 : Reduces O 2184 2184 := by simpa only [map_ofNat] using f.co.specialize (2184:ℂ)
  have n2592 : Reduces O 2592 2592 := by simpa only [map_ofNat] using f.co.specialize (2592:ℂ)
  have n2640 : Reduces O 2640 2640 := by simpa only [map_ofNat] using f.co.specialize (2640:ℂ)
  have n3420 : Reduces O 3420 3420 := by simpa only [map_ofNat] using f.co.specialize (3420:ℂ)
  have n4896 : Reduces O 4896 4896 := by simpa only [map_ofNat] using f.co.specialize (4896:ℂ)
  have n5024 : Reduces O 5024 5024 := by simpa only [map_ofNat] using f.co.specialize (5024:ℂ)
  have n5782 : Reduces O 5782 5782 := by simpa only [map_ofNat] using f.co.specialize (5782:ℂ)
  have n7296 : Reduces O 7296 7296 := by simpa only [map_ofNat] using f.co.specialize (7296:ℂ)
  have n9456 : Reduces O 9456 9456 := by simpa only [map_ofNat] using f.co.specialize (9456:ℂ)
  have n13628 : Reduces O 13628 13628 := by simpa only [map_ofNat] using f.co.specialize (13628:ℂ)
  have n32644 : Reduces O 32644 32644 := by simpa only [map_ofNat] using f.co.specialize (32644:ℂ)
  have n34692 : Reduces O 34692 34692 := by simpa only [map_ofNat] using f.co.specialize (34692:ℂ)
  have n354732 : Reduces O 354732 354732 := by simpa only [map_ofNat] using f.co.specialize (354732:ℂ)
  have v0 := ((h41.pow 5).mul ((h8.mul ((h8.mul (n72.mul (h3.mul (h0.pow 8)))).add ((h6.mul ((n144.neg).mul (h2.mul (h0.pow 8)))).add ((h4.mul ((h4.mul (n72.mul (h2.mul (h0.pow 6)))).add (n60.mul (h3.mul (h2.mul (h0.pow 8)))))).add ((h3.mul ((h3.mul (n570.mul (h2.mul (h0.pow 10)))).add (n682.mul ((h2.pow 2).mul (h0.pow 6))))).add ((n144.neg).mul (h2.mul (h0.pow 8)))))))).add ((h6.mul ((h4.mul ((n48.neg).mul ((h2.pow 2).mul (h0.pow 8)))).add ((h3.mul ((n1140.neg).mul ((h2.pow 2).mul (h0.pow 10)))).add ((n1364.neg).mul ((h2.pow 3).mul (h0.pow 6)))))).add ((h4.mul ((h4.mul ((h4.mul (n24.mul ((h2.pow 2).mul (h0.pow 6)))).add ((h3.mul (n582.mul ((h2.pow 2).mul (h0.pow 8)))).add (n5782.mul ((h2.pow 3).mul (h0.pow 4)))))).add ((h3.mul ((h3.mul (n285.mul ((h2.pow 2).mul (h0.pow 10)))).add (n341.mul ((h2.pow 3).mul (h0.pow 6))))).add ((n48.neg).mul ((h2.pow 2).mul (h0.pow 8)))))).add ((h3.mul ((n1140.neg).mul ((h2.pow 2).mul (h0.pow 10)))).add ((n5024.neg).mul ((h2.pow 3).mul (h0.pow 6)))))))).add (f.ri.mul ((h57.mul (h41.mul ((h4.mul (n64.mul ((h2.pow 2).mul (h0.pow 6)))).add ((h3.mul (n8.mul ((h2.pow 2).mul (h0.pow 8)))).add (n416.mul ((h2.pow 3).mul (h0.pow 4))))))).add ((h56.mul ((h41.pow 2).mul ((h8.mul (n192.mul (h2.mul (h0.pow 6)))).add ((h4.mul ((n96.neg).mul ((h2.pow 2).mul (h0.pow 6)))).add ((h3.mul (n212.mul ((h2.pow 2).mul (h0.pow 8)))).add (n2640.mul ((h2.pow 3).mul (h0.pow 4)))))))).add ((h55.mul ((h41.pow 3).mul ((h8.mul ((n288.neg).mul (h2.mul (h0.pow 6)))).add ((h4.mul ((n432.neg).mul ((h2.pow 2).mul (h0.pow 6)))).add ((h3.mul ((n976.neg).mul ((h2.pow 2).mul (h0.pow 8)))).add ((n7296.neg).mul ((h2.pow 3).mul (h0.pow 4)))))))).add ((h54.mul ((h41.pow 4).mul ((h8.mul ((n864.neg).mul (h2.mul (h0.pow 6)))).add ((h4.mul (n1656.mul ((h2.pow 2).mul (h0.pow 6)))).add ((h3.mul (n2184.mul ((h2.pow 2).mul (h0.pow 8)))).add ((n32644.neg).mul ((h2.pow 3).mul (h0.pow 4)))))))).add ((h53.mul ((h41.pow 5).mul ((h8.mul (n2016.mul (h2.mul (h0.pow 6)))).add ((h4.mul ((n2136.neg).mul ((h2.pow 2).mul (h0.pow 6)))).add ((h3.mul (n4896.mul ((h2.pow 2).mul (h0.pow 8)))).add ((n13628.neg).mul ((h2.pow 3).mul (h0.pow 4)))))))).add ((h52.mul ((h41.pow 6).mul ((h8.mul ((n2592.neg).mul (h2.mul (h0.pow 6)))).add ((h4.mul (n1944.mul ((h2.pow 2).mul (h0.pow 6)))).add ((h3.mul ((n9456.neg).mul ((h2.pow 2).mul (h0.pow 8)))).add (n354732.mul ((h2.pow 3).mul (h0.pow 4)))))))).add ((h41.pow 5).mul ((h8.mul ((n432.neg).mul (h7.mul (h2.mul (h0.pow 6))))).add (h7.mul ((h4.mul ((n144.neg).mul ((h2.pow 2).mul (h0.pow 6)))).add ((h3.mul ((n3420.neg).mul ((h2.pow 2).mul (h0.pow 8)))).add ((n34692.neg).mul ((h2.pow 3).mul (h0.pow 4)))))))))))))))
  have hit := v0.unique hr
  simp only [show ∀ d : ResidueField O, rf d 0 = 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 1 = (d+(0:ℕ))*rf d 0 from fun _ => rfl,show ∀ d : ResidueField O, rf d 2 = (d+(1:ℕ))*rf d 1 from fun _ => rfl,show ∀ d : ResidueField O, rf d 3 = (d+(2:ℕ))*rf d 2 from fun _ => rfl,show ∀ d : ResidueField O, rf d 4 = (d+(3:ℕ))*rf d 3 from fun _ => rfl,show ∀ d : ResidueField O, rf d 5 = (d+(4:ℕ))*rf d 4 from fun _ => rfl,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at hit
  unfold rel
  linear_combination hit

end QSR.Integration.Ord.AxisField.Lower.SieveSv
