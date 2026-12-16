import Scale76
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

theorem ps_red76 {F : Type} [Field F] {O : ValuationSubring F}
    {a w j x d f v p : F} {ya yw yj yx yd yf yv yp : ResidueField O}
    (ha : Reduces O a ya)
    (hw : Reduces O w yw)
    (hj : Reduces O j yj)
    (hx : Reduces O x yx)
    (hd : Reduces O d yd)
    (hf : Reduces O f yf)
    (hv : Reduces O v yv)
    (hp : Reduces O p yp)
    : Reduces O (ps76 a w j x d f v p) (ps76 ya yw yj yx yd yf yv yp) := by
  have r2 : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((2:ℕ):F) ((2:ℕ):ResidueField O) from ⟨(2:O),map_natCast O.subtype 2,map_natCast _ 2⟩)
  have r4 : Reduces O 4 4 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((4:ℕ):F) ((4:ℕ):ResidueField O) from ⟨(4:O),map_natCast O.subtype 4,map_natCast _ 4⟩)
  have r8 : Reduces O 8 8 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((8:ℕ):F) ((8:ℕ):ResidueField O) from ⟨(8:O),map_natCast O.subtype 8,map_natCast _ 8⟩)
  have r10 : Reduces O 10 10 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((10:ℕ):F) ((10:ℕ):ResidueField O) from ⟨(10:O),map_natCast O.subtype 10,map_natCast _ 10⟩)
  have r16 : Reduces O 16 16 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((16:ℕ):F) ((16:ℕ):ResidueField O) from ⟨(16:O),map_natCast O.subtype 16,map_natCast _ 16⟩)
  have r72 : Reduces O 72 72 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((72:ℕ):F) ((72:ℕ):ResidueField O) from ⟨(72:O),map_natCast O.subtype 72,map_natCast _ 72⟩)
  exact ((((r4.mul hj).mul (ha.pow 2)).mul hd).add (hw.mul ((((((r10.mul hp).mul hv).add ((r2.mul (hv.pow 2)).mul hx)).add (((r72.mul (ha.pow 2)).mul hd).mul hx)).sub ((r16.mul (ha.pow 2)).mul hf)).add ((r8.mul (ha.pow 2)).mul (hx.pow 3)))))

theorem hh_red76 {F : Type} [Field F] {O : ValuationSubring F}
    {a x d f g v p q r : F} {ya yx yd yf yg yv yp yq yr : ResidueField O}
    (ha : Reduces O a ya)
    (hx : Reduces O x yx)
    (hd : Reduces O d yd)
    (hf : Reduces O f yf)
    (hg : Reduces O g yg)
    (hv : Reduces O v yv)
    (hp : Reduces O p yp)
    (hq : Reduces O q yq)
    (hr : Reduces O r yr)
    : Reduces O (hh76 a x d f g v p q r) (hh76 ya yx yd yf yg yv yp yq yr) := by
  have r2 : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((2:ℕ):F) ((2:ℕ):ResidueField O) from ⟨(2:O),map_natCast O.subtype 2,map_natCast _ 2⟩)
  have r8 : Reduces O 8 8 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((8:ℕ):F) ((8:ℕ):ResidueField O) from ⟨(8:O),map_natCast O.subtype 8,map_natCast _ 8⟩)
  exact ((r8.mul (ha.pow 2)).mul (((((((((((r2.neg ).mul hp).mul hd).mul hx).add (hp.mul hf)).sub (hq.mul hd)).sub ((r2.mul hq).mul (hx.pow 2))).sub (hr.mul hx)).add ((r2.mul hv).mul (hd.pow 2))).add (((r2.mul hv).mul hf).mul hx)).add (hv.mul hg)))

theorem hs_red76 {F : Type} [Field F] {O : ValuationSubring F}
    {a w j x d f v p q r : F} {ya yw yj yx yd yf yv yp yq yr : ResidueField O}
    (ha : Reduces O a ya)
    (hw : Reduces O w yw)
    (hj : Reduces O j yj)
    (hx : Reduces O x yx)
    (hd : Reduces O d yd)
    (hf : Reduces O f yf)
    (hv : Reduces O v yv)
    (hp : Reduces O p yp)
    (hq : Reduces O q yq)
    (hr : Reduces O r yr)
    : Reduces O (hs76 a w j x d f v p q r) (hs76 ya yw yj yx yd yf yv yp yq yr) := by
  have r2 : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((2:ℕ):F) ((2:ℕ):ResidueField O) from ⟨(2:O),map_natCast O.subtype 2,map_natCast _ 2⟩)
  have r4 : Reduces O 4 4 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((4:ℕ):F) ((4:ℕ):ResidueField O) from ⟨(4:O),map_natCast O.subtype 4,map_natCast _ 4⟩)
  have r8 : Reduces O 8 8 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((8:ℕ):F) ((8:ℕ):ResidueField O) from ⟨(8:O),map_natCast O.subtype 8,map_natCast _ 8⟩)
  have r13 : Reduces O 13 13 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((13:ℕ):F) ((13:ℕ):ResidueField O) from ⟨(13:O),map_natCast O.subtype 13,map_natCast _ 13⟩)
  have r16 : Reduces O 16 16 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((16:ℕ):F) ((16:ℕ):ResidueField O) from ⟨(16:O),map_natCast O.subtype 16,map_natCast _ 16⟩)
  have r24 : Reduces O 24 24 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((24:ℕ):F) ((24:ℕ):ResidueField O) from ⟨(24:O),map_natCast O.subtype 24,map_natCast _ 24⟩)
  have r28 : Reduces O 28 28 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((28:ℕ):F) ((28:ℕ):ResidueField O) from ⟨(28:O),map_natCast O.subtype 28,map_natCast _ 28⟩)
  have r36 : Reduces O 36 36 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((36:ℕ):F) ((36:ℕ):ResidueField O) from ⟨(36:O),map_natCast O.subtype 36,map_natCast _ 36⟩)
  have r52 : Reduces O 52 52 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((52:ℕ):F) ((52:ℕ):ResidueField O) from ⟨(52:O),map_natCast O.subtype 52,map_natCast _ 52⟩)
  exact (((hj.mul (ha.pow 2)).mul (((((r4.mul hp).mul hx).sub (r2.mul hq)).add ((r8.mul hv).mul hd)).add ((r16.mul hv).mul (hx.pow 2)))).add (hw.mul ((((((((r13.mul hp).mul (hv.pow 2)).add (((r16.mul hp).mul (ha.pow 2)).mul hd)).add (((r28.mul hp).mul (ha.pow 2)).mul (hx.pow 2))).add (((r52.mul hq).mul (ha.pow 2)).mul hx)).add ((r8.mul hr).mul (ha.pow 2))).add ((((r24.mul hv).mul (ha.pow 2)).mul hd).mul hx)).sub (((r36.mul hv).mul (ha.pow 2)).mul hf))))

theorem mix_red76 {F : Type} [Field F] {O : ValuationSubring F}
    {c x d f v p z l n : F} {yc yx yd yf yv yp yz yl yn : ResidueField O}
    (hc : Reduces O c yc)
    (hx : Reduces O x yx)
    (hd : Reduces O d yd)
    (hf : Reduces O f yf)
    (hv : Reduces O v yv)
    (hp : Reduces O p yp)
    (hz : Reduces O z yz)
    (hl : Reduces O l yl)
    (hn : Reduces O n yn)
    : Reduces O (mix76 c x d f v p z l n) (mix76 yc yx yd yf yv yp yz yl yn) := by
  have r2 : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((2:ℕ):F) ((2:ℕ):ResidueField O) from ⟨(2:O),map_natCast O.subtype 2,map_natCast _ 2⟩)
  have r4 : Reduces O 4 4 := by simpa only [Nat.cast_ofNat] using
    (show Reduces O ((4:ℕ):F) ((4:ℕ):ResidueField O) from ⟨(4:O),map_natCast O.subtype 4,map_natCast _ 4⟩)
  exact (r4.mul ((((hl.mul (hp.add (hc.mul hd))).sub ((r2.mul ((hl.mul hv).add ((hc.mul hd).mul hz))).mul hx)).add (hn.mul hv)).add ((hc.mul hf).mul hz)))


end QSR.Integration.Ord.AxisField.Lower
