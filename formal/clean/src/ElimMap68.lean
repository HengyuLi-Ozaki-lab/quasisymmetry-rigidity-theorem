import Terms68

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open IsLocalRing

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 13000000
set_option maxRecDepth 9000

/-! Polynomial evaluation commutes with the residue homomorphism. -/

theorem elim_map_R68 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (c w u x y dx dy ddy : R) :
    f (R68 c w u x y dx dy ddy) =
    R68 (f c) (f w) (f u) (f x) (f y) (f dx) (f dy) (f ddy) := by
  simp only [R68,map_sub,map_neg,map_add,map_mul,map_pow,map_ofNat]

theorem elim_red_R68 {F : Type} [Field F] {O : ValuationSubring F}
    {c w u x y dx dy ddy : F} {C W U X Y X' Y' Y'' : ResidueField O}
    (hc : Reduces O c C) (hw : Reduces O w W) (hu : Reduces O u U)
    (hx : Reduces O x X) (hy : Reduces O y Y) (hdx : Reduces O dx X')
    (hdy : Reduces O dy Y') (hddy : Reduces O ddy Y'') :
    Reduces O (R68 c w u x y dx dy ddy) (R68 C W U X Y X' Y' Y'') := by
  obtain ⟨c₀,rfl,rfl⟩ := hc
  obtain ⟨w₀,rfl,rfl⟩ := hw
  obtain ⟨u₀,rfl,rfl⟩ := hu
  obtain ⟨x₀,rfl,rfl⟩ := hx
  obtain ⟨y₀,rfl,rfl⟩ := hy
  obtain ⟨d₀,rfl,rfl⟩ := hdx
  obtain ⟨d₁,rfl,rfl⟩ := hdy
  obtain ⟨d₂,rfl,rfl⟩ := hddy
  exact ⟨R68 c₀ w₀ u₀ x₀ y₀ d₀ d₁ d₂,
    elim_map_R68 O.subtype _ _ _ _ _ _ _ _,
    elim_map_R68 (residue O) _ _ _ _ _ _ _ _⟩

theorem elim_map_DA68 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (c w u x y dx dy ddy : R) :
    f (DA68 c w u x y dx dy ddy) =
    DA68 (f c) (f w) (f u) (f x) (f y) (f dx) (f dy) (f ddy) := by
  simp only [DA68,map_sub,map_neg,map_add,map_mul,map_pow,map_ofNat]

theorem elim_red_DA68 {F : Type} [Field F] {O : ValuationSubring F}
    {c w u x y dx dy ddy : F} {C W U X Y X' Y' Y'' : ResidueField O}
    (hc : Reduces O c C) (hw : Reduces O w W) (hu : Reduces O u U)
    (hx : Reduces O x X) (hy : Reduces O y Y) (hdx : Reduces O dx X')
    (hdy : Reduces O dy Y') (hddy : Reduces O ddy Y'') :
    Reduces O (DA68 c w u x y dx dy ddy) (DA68 C W U X Y X' Y' Y'') := by
  obtain ⟨c₀,rfl,rfl⟩ := hc
  obtain ⟨w₀,rfl,rfl⟩ := hw
  obtain ⟨u₀,rfl,rfl⟩ := hu
  obtain ⟨x₀,rfl,rfl⟩ := hx
  obtain ⟨y₀,rfl,rfl⟩ := hy
  obtain ⟨d₀,rfl,rfl⟩ := hdx
  obtain ⟨d₁,rfl,rfl⟩ := hdy
  obtain ⟨d₂,rfl,rfl⟩ := hddy
  exact ⟨DA68 c₀ w₀ u₀ x₀ y₀ d₀ d₁ d₂,
    elim_map_DA68 O.subtype _ _ _ _ _ _ _ _,
    elim_map_DA68 (residue O) _ _ _ _ _ _ _ _⟩

theorem elim_map_DR68 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (c w u x y dx dy ddy : R) :
    f (DR68 c w u x y dx dy ddy) =
    DR68 (f c) (f w) (f u) (f x) (f y) (f dx) (f dy) (f ddy) := by
  simp only [DR68,map_sub,map_neg,map_add,map_mul,map_pow,map_ofNat]

theorem elim_red_DR68 {F : Type} [Field F] {O : ValuationSubring F}
    {c w u x y dx dy ddy : F} {C W U X Y X' Y' Y'' : ResidueField O}
    (hc : Reduces O c C) (hw : Reduces O w W) (hu : Reduces O u U)
    (hx : Reduces O x X) (hy : Reduces O y Y) (hdx : Reduces O dx X')
    (hdy : Reduces O dy Y') (hddy : Reduces O ddy Y'') :
    Reduces O (DR68 c w u x y dx dy ddy) (DR68 C W U X Y X' Y' Y'') := by
  obtain ⟨c₀,rfl,rfl⟩ := hc
  obtain ⟨w₀,rfl,rfl⟩ := hw
  obtain ⟨u₀,rfl,rfl⟩ := hu
  obtain ⟨x₀,rfl,rfl⟩ := hx
  obtain ⟨y₀,rfl,rfl⟩ := hy
  obtain ⟨d₀,rfl,rfl⟩ := hdx
  obtain ⟨d₁,rfl,rfl⟩ := hdy
  obtain ⟨d₂,rfl,rfl⟩ := hddy
  exact ⟨DR68 c₀ w₀ u₀ x₀ y₀ d₀ d₁ d₂,
    elim_map_DR68 O.subtype _ _ _ _ _ _ _ _,
    elim_map_DR68 (residue O) _ _ _ _ _ _ _ _⟩

theorem elim_map_DDA68 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (c w u x y dx dy ddy : R) :
    f (DDA68 c w u x y dx dy ddy) =
    DDA68 (f c) (f w) (f u) (f x) (f y) (f dx) (f dy) (f ddy) := by
  simp only [DDA68,map_sub,map_neg,map_add,map_mul,map_pow,map_ofNat]

theorem elim_red_DDA68 {F : Type} [Field F] {O : ValuationSubring F}
    {c w u x y dx dy ddy : F} {C W U X Y X' Y' Y'' : ResidueField O}
    (hc : Reduces O c C) (hw : Reduces O w W) (hu : Reduces O u U)
    (hx : Reduces O x X) (hy : Reduces O y Y) (hdx : Reduces O dx X')
    (hdy : Reduces O dy Y') (hddy : Reduces O ddy Y'') :
    Reduces O (DDA68 c w u x y dx dy ddy) (DDA68 C W U X Y X' Y' Y'') := by
  obtain ⟨c₀,rfl,rfl⟩ := hc
  obtain ⟨w₀,rfl,rfl⟩ := hw
  obtain ⟨u₀,rfl,rfl⟩ := hu
  obtain ⟨x₀,rfl,rfl⟩ := hx
  obtain ⟨y₀,rfl,rfl⟩ := hy
  obtain ⟨d₀,rfl,rfl⟩ := hdx
  obtain ⟨d₁,rfl,rfl⟩ := hdy
  obtain ⟨d₂,rfl,rfl⟩ := hddy
  exact ⟨DDA68 c₀ w₀ u₀ x₀ y₀ d₀ d₁ d₂,
    elim_map_DDA68 O.subtype _ _ _ _ _ _ _ _,
    elim_map_DDA68 (residue O) _ _ _ _ _ _ _ _⟩

theorem elim_map_G68 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (c w u x y dx dy ddy : R) :
    f (G68 c w u x y dx dy ddy) =
    G68 (f c) (f w) (f u) (f x) (f y) (f dx) (f dy) (f ddy) := by
  simp only [G68,map_sub,map_neg,map_add,map_mul,map_pow,map_ofNat]

theorem elim_red_G68 {F : Type} [Field F] {O : ValuationSubring F}
    {c w u x y dx dy ddy : F} {C W U X Y X' Y' Y'' : ResidueField O}
    (hc : Reduces O c C) (hw : Reduces O w W) (hu : Reduces O u U)
    (hx : Reduces O x X) (hy : Reduces O y Y) (hdx : Reduces O dx X')
    (hdy : Reduces O dy Y') (hddy : Reduces O ddy Y'') :
    Reduces O (G68 c w u x y dx dy ddy) (G68 C W U X Y X' Y' Y'') := by
  obtain ⟨c₀,rfl,rfl⟩ := hc
  obtain ⟨w₀,rfl,rfl⟩ := hw
  obtain ⟨u₀,rfl,rfl⟩ := hu
  obtain ⟨x₀,rfl,rfl⟩ := hx
  obtain ⟨y₀,rfl,rfl⟩ := hy
  obtain ⟨d₀,rfl,rfl⟩ := hdx
  obtain ⟨d₁,rfl,rfl⟩ := hdy
  obtain ⟨d₂,rfl,rfl⟩ := hddy
  exact ⟨G68 c₀ w₀ u₀ x₀ y₀ d₀ d₁ d₂,
    elim_map_G68 O.subtype _ _ _ _ _ _ _ _,
    elim_map_G68 (residue O) _ _ _ _ _ _ _ _⟩

end QSR.Integration.Ord.AxisField.Lower
