import CoreAL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TestAL
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [CommRing F]

variable {x y z r T W L J H N : K} {l j i G : ResidueField O}

noncomputable def facX (x y z r T W L J H : F) : F := (((-18432)*(z^2))+(((-2048)*(z^3))+(18432*z))) + (((((((-54263808)*((r^5)*(z^4)))+(((-42467328)*((r^6)*(z^5)))+((-11796480)*((r^4)*(z^3)))))+((((-761856)*((r^3)*(z^4)))+((-522240)*((r^2)*(z^3))))+(((-491520)*((r^4)*(z^5)))+((-147456)*((r^5)*(z^6))))))+(((((-86016)*(r*(z^2)))+((-65536)*(r*(z^3))))+(((-65536)*((r^2)*(z^4)))+((-36864)*((r^3)*(z^5)))))+((((-20480)*(z*(x^2)))+((-12288)*(z*y)))+(((-6144)*((r^4)*(z^6)))+((-3072)*(r*(z^4)))))))+((((((-3072)*((r^4)*(z^7)))+((-2560)*((z^2)*(x^2))))+(((-2304)*(y*(z^2)))+(1024*(x*(z^3)))))+(((4096*(z*(x^3)))+(4096*((r^3)*(z^6))))+((6144*((r^2)*(z^5)))+(12288*((r^5)*(z^7))))))+((((13312*(x*(z^2)))+(17408*(z*x)))+((294912*((r^6)*(z^6)))+(417792*((r^2)*(z^2)))))+(((6316032*((r^3)*(z^3)))+(9437184*((r^5)*(z^5))))+((15040512*((r^4)*(z^4)))+(56623104*((r^6)*(z^4))))))))+(((((56623104*((r^7)*(z^5)))+((((-1671168)*x)*((r^3)*(z^3)))+(((-1179648)*x)*((r^4)*(z^4)))))+(((((-491520)*x)*((r^2)*(z^2)))+(((-46080)*r)*(y*(z^2))))+((((-45056)*r)*((z^2)*(x^2)))+(((-33792)*y)*((r^2)*(z^3))))))+((((((-24576)*(r^2))*((z^3)*(x^2)))+(((-3072)*x)*((r^3)*(z^5))))+((((-2048)*r)*((z^3)*(x^2)))+(((-1536)*r)*(y*(z^3)))))+(((((-1024)*x)*((r^2)*(z^5)))+(((-512)*r)*(x*(z^4))))+(((512*x)*((r^3)*(z^6)))+((512*(r^2))*((z^4)*(x^2)))))))+((((((768*y)*((r^2)*(z^4)))+((4096*r)*((z^2)*(x^3))))+(((4096*x)*((r^2)*(z^4)))+((5632*z)*(x*y))))+((((12288*x)*((r^4)*(z^5)))+((20480*r)*(x*(z^3))))+(((98304*x)*((r^3)*(z^4)))+((98304*(r^2))*((z^2)*(x^2))))))+(((((98304*(r^3))*((z^3)*(x^2)))+((135168*y)*((r^2)*(z^2))))+(((135168*y)*((r^3)*(z^3)))+((140288*r)*(x*(z^2)))))+((((208896*x)*((r^2)*(z^3)))+((2359296*x)*((r^4)*(z^3))))+(((2359296*x)*((r^5)*(z^4)))+((5632*r)*(x*(y*(z^2))))))))))
theorem facX_map {G : Type} [CommRing G] (φ : F →+* G) (x y z r T W L J H : F) :
    φ (facX x y z r T W L J H) =
      facX (φ x) (φ y) (φ z) (φ r) (φ T) (φ W) (φ L) (φ J) (φ H) := by
  unfold facX
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one]
theorem facX_origin (z T W L J H : F) :
    facX 0 0 z 0 T W L J H = (((-18432)*(z^2))+(((-2048)*(z^3))+(18432*z))) := by
  unfold facX
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,add_zero,zero_add,neg_zero,
    zero_pow (by decide : (3:ℕ) ≠ 0),zero_pow (by decide : (4:ℕ) ≠ 0),
    zero_pow (by decide : (5:ℕ) ≠ 0),zero_pow (by decide : (6:ℕ) ≠ 0),
    zero_pow (by decide : (7:ℕ) ≠ 0),zero_pow (by decide : (8:ℕ) ≠ 0)]
theorem facX_read (rx : Reduces O x 0) (ry : Reduces O y 0) (rz : Reduces O z n) (rr : Reduces O r 0)
    (rt : Reduces O T t) (rw₀ : Reduces O W w) (rl : Reduces O L l) (rj : Reduces O J j) (ri : Reduces O H i) :
    Reduces O (facX x y z r T W L J H) ((((-18432)*(n^2))+(((-2048)*(n^3))+(18432*n)))) := by
  obtain ⟨x',hx,ex⟩ := rx
  obtain ⟨y',hy,ey⟩ := ry
  obtain ⟨z',hz,ez⟩ := rz
  obtain ⟨r',hr,er⟩ := rr
  obtain ⟨T',ht,et⟩ := rt
  obtain ⟨W',hw,ew⟩ := rw₀
  obtain ⟨L',hl,el⟩ := rl
  obtain ⟨J',hj,ej⟩ := rj
  obtain ⟨H',hh,eh⟩ := ri
  refine ⟨facX x' y' z' r' T' W' L' J' H',?_,?_⟩
  · change O.subtype (facX x' y' z' r' T' W' L' J' H') = _
    rw [facX_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,hx,hy,hz,hr,ht,hw,hl,hj,hh]
  · rw [facX_map,ex,ey,ez,er,et,ew,el,ej,eh,facX_origin]

noncomputable def facY (x y z r T W L J H : F) : F := (((-9216)*z)+((1024*(z^3))+(4608*(z^2)))) + ((((((-1830912)*((r^3)*(z^3)))+((-1622016)*((r^4)*(z^4))))+(((-208896)*((r^2)*(z^2)))+((-4608)*((r^3)*(z^5)))))+((((-1024)*((r^2)*(z^5)))+((-512)*(r*(z^4))))+((512*((r^3)*(z^6)))+(1792*(z*y)))))+((((9728*((r^2)*(z^4)))+(18432*((r^4)*(z^5))))+((18944*(r*(z^3)))+(43008*(r*(z^2)))))+(((122880*((r^3)*(z^4)))+(156672*((r^2)*(z^3))))+((3244032*((r^4)*(z^3)))+((3244032*((r^5)*(z^4)))+((1792*r)*(y*(z^2))))))))
theorem facY_map {G : Type} [CommRing G] (φ : F →+* G) (x y z r T W L J H : F) :
    φ (facY x y z r T W L J H) =
      facY (φ x) (φ y) (φ z) (φ r) (φ T) (φ W) (φ L) (φ J) (φ H) := by
  unfold facY
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one]
theorem facY_origin (z T W L J H : F) :
    facY 0 0 z 0 T W L J H = (((-9216)*z)+((1024*(z^3))+(4608*(z^2)))) := by
  unfold facY
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,add_zero,zero_add,neg_zero,
    zero_pow (by decide : (3:ℕ) ≠ 0),zero_pow (by decide : (4:ℕ) ≠ 0),
    zero_pow (by decide : (5:ℕ) ≠ 0),zero_pow (by decide : (6:ℕ) ≠ 0),
    zero_pow (by decide : (7:ℕ) ≠ 0),zero_pow (by decide : (8:ℕ) ≠ 0)]
theorem facY_read (rx : Reduces O x 0) (ry : Reduces O y 0) (rz : Reduces O z n) (rr : Reduces O r 0)
    (rt : Reduces O T t) (rw₀ : Reduces O W w) (rl : Reduces O L l) (rj : Reduces O J j) (ri : Reduces O H i) :
    Reduces O (facY x y z r T W L J H) ((((-9216)*n)+((1024*(n^3))+(4608*(n^2))))) := by
  obtain ⟨x',hx,ex⟩ := rx
  obtain ⟨y',hy,ey⟩ := ry
  obtain ⟨z',hz,ez⟩ := rz
  obtain ⟨r',hr,er⟩ := rr
  obtain ⟨T',ht,et⟩ := rt
  obtain ⟨W',hw,ew⟩ := rw₀
  obtain ⟨L',hl,el⟩ := rl
  obtain ⟨J',hj,ej⟩ := rj
  obtain ⟨H',hh,eh⟩ := ri
  refine ⟨facY x' y' z' r' T' W' L' J' H',?_,?_⟩
  · change O.subtype (facY x' y' z' r' T' W' L' J' H') = _
    rw [facY_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,hx,hy,hz,hr,ht,hw,hl,hj,hh]
  · rw [facY_map,ex,ey,ez,er,et,ew,el,ej,eh,facY_origin]

noncomputable def facC (x y z r T W L J H : F) : F := (((-442368)*(z^4))+(((-276480)*(z^5))+((-12288)*(z^6)))) + ((((((-1486356480)*((r^4)*(z^5)))+((-1358954496)*((r^5)*(z^6))))+(((-127401984)*((r^3)*(z^4)))+(((-39223296)*((r^2)*(z^5)))+((-28606464)*((r^3)*(z^6))))))+((((-15925248)*(r*(z^4)))+(((-5308416)*((r^4)*(z^7)))+((-1769472)*(r*(z^5)))))+(((-1327104)*((r^2)*(z^6)))+(((-147456)*((r^3)*(z^8)))+((-6144)*(r*(z^7)))))))+((((6144*((r^2)*(z^8)))+(141312*(r*(z^6))))+((270336*((r^2)*(z^7)))+((294912*((r^3)*(z^7)))+(294912*((r^4)*(z^8))))))+(((7077888*((r^5)*(z^7)))+((95551488*((r^2)*(z^4)))+(403439616*((r^4)*(z^6)))))+((491913216*((r^3)*(z^5)))+((1358954496*((r^5)*(z^5)))+(1358954496*((r^6)*(z^6))))))))
theorem facC_map {G : Type} [CommRing G] (φ : F →+* G) (x y z r T W L J H : F) :
    φ (facC x y z r T W L J H) =
      facC (φ x) (φ y) (φ z) (φ r) (φ T) (φ W) (φ L) (φ J) (φ H) := by
  unfold facC
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one]
theorem facC_origin (z T W L J H : F) :
    facC 0 0 z 0 T W L J H = (((-442368)*(z^4))+(((-276480)*(z^5))+((-12288)*(z^6)))) := by
  unfold facC
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,add_zero,zero_add,neg_zero,
    zero_pow (by decide : (3:ℕ) ≠ 0),zero_pow (by decide : (4:ℕ) ≠ 0),
    zero_pow (by decide : (5:ℕ) ≠ 0),zero_pow (by decide : (6:ℕ) ≠ 0),
    zero_pow (by decide : (7:ℕ) ≠ 0),zero_pow (by decide : (8:ℕ) ≠ 0)]
theorem facC_read (rx : Reduces O x 0) (ry : Reduces O y 0) (rz : Reduces O z n) (rr : Reduces O r 0)
    (rt : Reduces O T t) (rw₀ : Reduces O W w) (rl : Reduces O L l) (rj : Reduces O J j) (ri : Reduces O H i) :
    Reduces O (facC x y z r T W L J H) ((((-442368)*(n^4))+(((-276480)*(n^5))+((-12288)*(n^6))))) := by
  obtain ⟨x',hx,ex⟩ := rx
  obtain ⟨y',hy,ey⟩ := ry
  obtain ⟨z',hz,ez⟩ := rz
  obtain ⟨r',hr,er⟩ := rr
  obtain ⟨T',ht,et⟩ := rt
  obtain ⟨W',hw,ew⟩ := rw₀
  obtain ⟨L',hl,el⟩ := rl
  obtain ⟨J',hj,ej⟩ := rj
  obtain ⟨H',hh,eh⟩ := ri
  refine ⟨facC x' y' z' r' T' W' L' J' H',?_,?_⟩
  · change O.subtype (facC x' y' z' r' T' W' L' J' H') = _
    rw [facC_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,hx,hy,hz,hr,ht,hw,hl,hj,hh]
  · rw [facC_map,ex,ey,ez,er,et,ew,el,ej,eh,facC_origin]

end QSR.Integration.Ord.AxisField.Lower.TestAL
