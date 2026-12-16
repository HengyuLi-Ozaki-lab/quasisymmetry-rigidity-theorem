import Ops0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 950000000
set_option maxRecDepth 220000
attribute [local instance] czW1f

theorem readM1 {O : ValuationSubring K} (co : ConstantsIn O)
    {Y a l r0 x : K}
    {rY ra rl rr0 rx : ResidueField O}
    (hY : Reduces O Y rY) (ha : Reduces O a ra) (hl : Reduces O l rl) (hr0 : Reduces O r0 rr0) (hx : Reduces O x rx) :
    Reduces O (M1 Y a l r0 x) (M1 rY ra rl rr0 rx) := by
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have n25 : Reduces O 25 25 := by simpa only [map_ofNat] using co.specialize (25:ℂ)
  have n28 : Reduces O 28 28 := by simpa only [map_ofNat] using co.specialize (28:ℂ)
  exact (((((n25.mul (hY.pow 2)).mul hr0).sub ((n28.mul hY).mul hx)).sub ((n3.mul (ha.pow 2)).mul hr0)).sub ((n2.mul ha).mul hl))

theorem readM2 {O : ValuationSubring K} (co : ConstantsIn O)
    {Y a c d l p7 r0 s0 x : K}
    {rY ra rc rd rl rp7 rr0 rs0 rx : ResidueField O}
    (hY : Reduces O Y rY) (ha : Reduces O a ra) (hc : Reduces O c rc) (hd : Reduces O d rd) (hl : Reduces O l rl) (hp7 : Reduces O p7 rp7) (hr0 : Reduces O r0 rr0) (hs0 : Reduces O s0 rs0) (hx : Reduces O x rx) :
    Reduces O (M2 Y a c d l p7 r0 s0 x) (M2 rY ra rc rd rl rp7 rr0 rs0 rx) := by
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have n6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have n7 : Reduces O 7 7 := by simpa only [map_ofNat] using co.specialize (7:ℂ)
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have n18 : Reduces O 18 18 := by simpa only [map_ofNat] using co.specialize (18:ℂ)
  have n28 : Reduces O 28 28 := by simpa only [map_ofNat] using co.specialize (28:ℂ)
  have n51 : Reduces O 51 51 := by simpa only [map_ofNat] using co.specialize (51:ℂ)
  have n58 : Reduces O 58 58 := by simpa only [map_ofNat] using co.specialize (58:ℂ)
  have n60 : Reduces O 60 60 := by simpa only [map_ofNat] using co.specialize (60:ℂ)
  have n88 : Reduces O 88 88 := by simpa only [map_ofNat] using co.specialize (88:ℂ)
  have n108 : Reduces O 108 108 := by simpa only [map_ofNat] using co.specialize (108:ℂ)
  have n184 : Reduces O 184 184 := by simpa only [map_ofNat] using co.specialize (184:ℂ)
  exact (((((((((((((((((((n51.mul (hY.pow 4)).mul (hr0.pow 2)).sub (((n184.mul (hY.pow 3)).mul hr0).mul hx)).add ((n18.mul (hY.pow 3)).mul hs0)).add (((n58.mul (hY.pow 2)).mul (ha.pow 2)).mul (hr0.pow 2))).sub ((((n4.mul (hY.pow 2)).mul ha).mul hl).mul hr0)).add ((n6.mul (hY.pow 2)).mul hc)).sub ((n28.mul (hY.pow 2)).mul hd)).add ((n108.mul (hY.pow 2)).mul (hx.pow 2))).sub ((((n88.mul hY).mul (ha.pow 2)).mul hr0).mul hx)).sub (((n6.mul hY).mul (ha.pow 2)).mul hs0)).add ((((n8.mul hY).mul ha).mul hl).mul hx)).add (((n6.mul hY).mul ha).mul hp7)).add ((n7.mul (ha.pow 4)).mul (hr0.pow 2))).add (((n4.mul (ha.pow 3)).mul hl).mul hr0)).add ((n2.mul (ha.pow 2)).mul hc)).sub ((n4.mul (ha.pow 2)).mul hd)).add ((ha.pow 2).mul (hl.pow 2))).add ((n60.mul (ha.pow 2)).mul (hx.pow 2)))

theorem readM3 {O : ValuationSubring K} (co : ConstantsIn O)
    {D E F Y a c d f l p5 p6 p7 p8 u x : K}
    {rD rE rF rY ra rc rd rf rl rp5 rp6 rp7 rp8 ru rx : ResidueField O}
    (hD : Reduces O D rD) (hE : Reduces O E rE) (hF : Reduces O F rF) (hY : Reduces O Y rY) (ha : Reduces O a ra) (hc : Reduces O c rc) (hd : Reduces O d rd) (hf : Reduces O f rf) (hl : Reduces O l rl) (hp5 : Reduces O p5 rp5) (hp6 : Reduces O p6 rp6) (hp7 : Reduces O p7 rp7) (hp8 : Reduces O p8 rp8) (hu : Reduces O u ru) (hx : Reduces O x rx) :
    Reduces O (M3 D E F Y a c d f l p5 p6 p7 p8 u x) (M3 rD rE rF rY ra rc rd rf rl rp5 rp6 rp7 rp8 ru rx) := by
  have n2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have n6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have n7 : Reduces O 7 7 := by simpa only [map_ofNat] using co.specialize (7:ℂ)
  have n8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have n9 : Reduces O 9 9 := by simpa only [map_ofNat] using co.specialize (9:ℂ)
  have n11 : Reduces O 11 11 := by simpa only [map_ofNat] using co.specialize (11:ℂ)
  have n12 : Reduces O 12 12 := by simpa only [map_ofNat] using co.specialize (12:ℂ)
  have n16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have n18 : Reduces O 18 18 := by simpa only [map_ofNat] using co.specialize (18:ℂ)
  have n20 : Reduces O 20 20 := by simpa only [map_ofNat] using co.specialize (20:ℂ)
  have n24 : Reduces O 24 24 := by simpa only [map_ofNat] using co.specialize (24:ℂ)
  have n28 : Reduces O 28 28 := by simpa only [map_ofNat] using co.specialize (28:ℂ)
  have n32 : Reduces O 32 32 := by simpa only [map_ofNat] using co.specialize (32:ℂ)
  have n34 : Reduces O 34 34 := by simpa only [map_ofNat] using co.specialize (34:ℂ)
  have n36 : Reduces O 36 36 := by simpa only [map_ofNat] using co.specialize (36:ℂ)
  have n52 : Reduces O 52 52 := by simpa only [map_ofNat] using co.specialize (52:ℂ)
  have n68 : Reduces O 68 68 := by simpa only [map_ofNat] using co.specialize (68:ℂ)
  have n76 : Reduces O 76 76 := by simpa only [map_ofNat] using co.specialize (76:ℂ)
  have n80 : Reduces O 80 80 := by simpa only [map_ofNat] using co.specialize (80:ℂ)
  have n104 : Reduces O 104 104 := by simpa only [map_ofNat] using co.specialize (104:ℂ)
  have n132 : Reduces O 132 132 := by simpa only [map_ofNat] using co.specialize (132:ℂ)
  have n244 : Reduces O 244 244 := by simpa only [map_ofNat] using co.specialize (244:ℂ)
  exact ((((((((((((((((((((((((((((((((((((((((n11.mul (hD.pow 3)).sub (((n132.mul (hD.pow 2)).mul hY).mul hx)).sub (((n2.mul (hD.pow 2)).mul ha).mul hl)).add (((n34.mul hD).mul hE).mul hY)).add (((n36.mul hD).mul (hY.pow 2)).mul hc)).sub (((n76.mul hD).mul (hY.pow 2)).mul hd)).add (((n244.mul hD).mul (hY.pow 2)).mul (hx.pow 2))).add (((((n8.mul hD).mul hY).mul ha).mul hl).mul hx)).add ((((n6.mul hD).mul hY).mul ha).mul hp7)).sub (((n8.mul hD).mul (ha.pow 2)).mul hc)).sub (((n12.mul hD).mul (ha.pow 2)).mul hd)).sub ((hD.mul (ha.pow 2)).mul (hl.pow 2))).add (((n20.mul hD).mul (ha.pow 2)).mul (hx.pow 2))).sub (((n68.mul hE).mul (hY.pow 2)).mul hx)).add (((n20.mul hE).mul (ha.pow 2)).mul hx)).add ((n4.mul hF).mul (hY.pow 2))).sub ((n4.mul hF).mul (ha.pow 2))).sub (((n28.mul (hY.pow 3)).mul hc).mul hx)).add (((n104.mul (hY.pow 3)).mul hd).mul hx)).sub ((n8.mul (hY.pow 3)).mul hf)).sub ((n80.mul (hY.pow 3)).mul (hx.pow 3))).sub (((n12.mul (hY.pow 2)).mul (ha.pow 2)).mul hp6)).add ((n4.mul (hY.pow 2)).mul (ha.pow 2))).sub ((((hY.pow 2).mul ha).mul hc).mul hl)).sub ((((n8.mul (hY.pow 2)).mul ha).mul hl).mul (hx.pow 2))).sub ((((n12.mul (hY.pow 2)).mul ha).mul hp7).mul hx)).add (((n6.mul (hY.pow 2)).mul hc).mul hp8)).sub ((((n28.mul hY).mul (ha.pow 2)).mul hc).mul hx)).add ((((n104.mul hY).mul (ha.pow 2)).mul hd).mul hx)).sub (((n8.mul hY).mul (ha.pow 2)).mul hf)).sub (((n80.mul hY).mul (ha.pow 2)).mul (hx.pow 3))).add ((n4.mul (ha.pow 4)).mul hp6)).sub (n8.mul (ha.pow 4))).add (((n3.mul (ha.pow 3)).mul hc).mul hl)).sub (((n8.mul (ha.pow 3)).mul hl).mul (hx.pow 2))).sub (((n12.mul (ha.pow 3)).mul hp7).mul hx)).sub (((n2.mul (ha.pow 2)).mul hc).mul hp8)).add ((hu.pow 3).mul (((n4.mul (hc.pow 3)).add ((n8.mul (hc.pow 2)).mul hd)).add ((n16.mul (hc.pow 2)).mul (hx.pow 2))))).add ((hu.pow 2).mul (((((((((((n11.mul hD).mul (hc.pow 2)).sub (((n8.mul hD).mul hc).mul hd)).sub (((n16.mul hD).mul hc).mul (hx.pow 2))).add ((n4.mul hF).mul hc)).sub ((((n32.mul hY).mul hc).mul hd).mul hx)).sub (((n8.mul hY).mul hc).mul hf)).sub (((n6.mul (ha.pow 2)).mul hc).mul hp6)).add ((n4.mul (ha.pow 2)).mul hc)).add ((n4.mul (ha.pow 2)).mul hd)).add ((ha.mul (hc.pow 2)).mul hl)))).add (hu.mul ((((((((((((((((((((((((((((((((((((((n18.mul (hD.pow 2)).mul hc).sub ((n16.mul (hD.pow 2)).mul hd)).add ((n32.mul (hD.pow 2)).mul (hx.pow 2))).sub (((n32.mul hD).mul hE).mul hx)).add ((n4.mul hD).mul hF)).sub ((((n52.mul hD).mul hY).mul hc).mul hx)).add ((((n80.mul hD).mul hY).mul hd).mul hx)).sub (((n8.mul hD).mul hY).mul hf)).sub (((n32.mul hD).mul hY).mul (hx.pow 3))).sub (((n8.mul hD).mul (ha.pow 2)).mul hp6)).add ((n8.mul hD).mul (ha.pow 2))).sub ((((n2.mul hD).mul ha).mul hc).mul hl)).add (((n4.mul hD).mul hc).mul hp8)).add (n4.mul (hE.pow 2))).add (((n18.mul hE).mul hY).mul hc)).sub (((n16.mul hE).mul hY).mul hd)).add (((n32.mul hE).mul hY).mul (hx.pow 2))).sub (((n8.mul hF).mul hY).mul hx)).add ((n9.mul (hY.pow 2)).mul (hc.pow 2))).sub (((n20.mul (hY.pow 2)).mul hc).mul hd)).sub (((n8.mul (hY.pow 2)).mul hc).mul (hx.pow 2))).add ((n16.mul (hY.pow 2)).mul (hd.pow 2))).sub (((n32.mul (hY.pow 2)).mul hd).mul (hx.pow 2))).add (((n16.mul (hY.pow 2)).mul hf).mul hx)).add ((((n16.mul hY).mul (ha.pow 2)).mul hp6).mul hx)).sub (((n4.mul hY).mul (ha.pow 2)).mul hx)).add (((((n4.mul hY).mul ha).mul hc).mul hl).mul hx)).sub ((((n8.mul hY).mul hc).mul hp8).mul hx)).add ((n6.mul (ha.pow 3)).mul hl)).sub ((n2.mul (ha.pow 3)).mul hp5)).sub ((n7.mul (ha.pow 2)).mul (hc.pow 2))).sub (((n4.mul (ha.pow 2)).mul hc).mul hd)).sub (((n2.mul (ha.pow 2)).mul hc).mul (hl.pow 2))).add (((n24.mul (ha.pow 2)).mul hc).mul (hx.pow 2))).add ((n16.mul (ha.pow 2)).mul (hd.pow 2))).sub (((n32.mul (ha.pow 2)).mul hd).mul (hx.pow 2))).add (((n16.mul (ha.pow 2)).mul hf).mul hx))))

end QSR.Integration.Ord.AxisField.Lower.Time0t
