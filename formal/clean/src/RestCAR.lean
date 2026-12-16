import DefsAP
import DefsAQ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.JointAR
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
open TestAL RawAP

noncomputable def Cx {F : Type} [CommRing F] (n : F) := ((-2048*n^3)+((-18432*n^2)+(18432*n)))

theorem Cx_map {F G : Type} [CommRing F] [CommRing G] (φ : F →+* G) (n : F) :
    φ (Cx n) = Cx (φ n) := by
  unfold Cx
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one,map_sub,map_zero]

theorem Cx_read {n : K} {n₀ : ResidueField O}
    (rn : Reduces O n n₀) :
    Reduces O (Cx n) (Cx n₀) := by
  obtain ⟨n',hn,en⟩ := rn
  refine ⟨Cx n',?_,?_⟩
  · change O.subtype (Cx n') = _
    rw [Cx_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,hn]
  · rw [Cx_map,en]
noncomputable def Cy {F : Type} [CommRing F] (n : F) := ((1024*n^3)+((4608*n^2)+(-9216*n)))

theorem Cy_map {F G : Type} [CommRing F] [CommRing G] (φ : F →+* G) (n : F) :
    φ (Cy n) = Cy (φ n) := by
  unfold Cy
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one,map_sub,map_zero]

theorem Cy_read {n : K} {n₀ : ResidueField O}
    (rn : Reduces O n n₀) :
    Reduces O (Cy n) (Cy n₀) := by
  obtain ⟨n',hn,en⟩ := rn
  refine ⟨Cy n',?_,?_⟩
  · change O.subtype (Cy n') = _
    rw [Cy_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,hn]
  · rw [Cy_map,en]
noncomputable def Cz {F : Type} [CommRing F] (n ξ t w L J H : F) := ((((-18432*J*n^2)+(-221184*L*n^2))+((2048*n^3*t)+(-55296*n^3*ξ)))+(((6656*n^2*t)+(59904*n^2*w))+((4608*n*t)+(-138240*n*w))))
noncomputable def CR {F : Type} [CommRing F] (e n ξ X Y t w L J H : F) := ((((((((1024*H*X^3*e^4*n^4*ξ^2)+((2048*H*X^3*e^3*n^3*ξ)+(-3072*H*X^3*e^3*n^2*ξ)))+(((1024*H*X^3*e^2*n^2)+(-3072*H*X^3*e^2*n))+((256*H*X^2*e^4*n^6*ξ^3)+(256*H*X^2*e^3*n^5*ξ^2))))+((((-7680*H*X^2*e^3*n^4*ξ^2)+(-256*H*X^2*e^2*n^4*ξ))+((-15360*H*X^2*e^2*n^3*ξ)+(22528*H*X^2*e^2*n^2*ξ)))+(((-256*H*X^2*e*n^3)+(-7680*H*X^2*e*n^2))+((22528*H*X^2*e*n)+(768*H*X*Y*e^3*n^4*ξ^2)))))+(((((1536*H*X*Y*e^2*n^3*ξ)+(-2560*H*X*Y*e^2*n^2*ξ))+((768*H*X*Y*e*n^2)+(-2560*H*X*Y*e*n)))+(((-1024*H*X*e^3*n^6*ξ^3)+(-1536*H*X*e^2*n^5*ξ^2))+((14336*H*X*e^2*n^4*ξ^2)+(27648*H*X*e*n^3*ξ))))+((((-36864*H*X*e*n^2*ξ)+(512*H*X*n^3))+((13312*H*X*n^2)+(-36864*H*X*n)))+(((256*H*Y*e^3*n^6*ξ^3)+(256*H*Y*e^2*n^5*ξ^2))+((-3072*H*Y*e^2*n^4*ξ^2)+(-256*H*Y*e*n^4*ξ))))))+(((((-5120*H*Y*e*n^3*ξ)+((9216*H*Y*e*n^2*ξ)+(-256*H*Y*n^3)))+(((-2048*H*Y*n^2)+(9216*H*Y*n))+((1024*J*X^3*e^4*n^4*ξ^2)+(2048*J*X^3*e^3*n^3*ξ))))+((((1024*J*X^3*e^2*n^2)+(256*J*X^2*e^4*n^6*ξ^3))+((256*J*X^2*e^3*n^5*ξ^2)+(-8704*J*X^2*e^3*n^4*ξ^2)))+(((-256*J*X^2*e^2*n^4*ξ)+(-17408*J*X^2*e^2*n^3*ξ))+((-256*J*X^2*e*n^3)+(-8704*J*X^2*e*n^2)))))+(((((768*J*X*Y*e^3*n^4*ξ^2)+(1536*J*X*Y*e^2*n^3*ξ))+((768*J*X*Y*e*n^2)+(-1024*J*X*e^3*n^6*ξ^3)))+(((-1536*J*X*e^2*n^5*ξ^2)+(22528*J*X*e^2*n^4*ξ^2))+((45056*J*X*e*n^3*ξ)+(512*J*X*n^3))))+((((22528*J*X*n^2)+(256*J*Y*e^3*n^6*ξ^3))+((256*J*Y*e^2*n^5*ξ^2)+(-2560*J*Y*e^2*n^4*ξ^2)))+(((-256*J*Y*e*n^4*ξ)+(-5120*J*Y*e*n^3*ξ))+((-256*J*Y*n^3)+(-2560*J*Y*n^2)))))))+((((((-18432*J*e*n^4*ξ^2)+((-36864*J*n^3*ξ)+(1024*L*X^4*e^5*n^4*ξ^2)))+(((2048*L*X^4*e^4*n^3*ξ)+(1024*L*X^4*e^3*n^2))+((-2560*L*X^3*e^5*n^6*ξ^3)+(-1536*L*X^3*e^4*n^5*ξ^2))))+((((13312*L*X^3*e^4*n^4*ξ^2)+(4608*L*X^3*e^3*n^4*ξ))+((26624*L*X^3*e^3*n^3*ξ)+(3584*L*X^3*e^2*n^3)))+(((13312*L*X^3*e^2*n^2)+(2560*L*X^2*Y*e^4*n^4*ξ^2))+((5120*L*X^2*Y*e^3*n^3*ξ)+(2560*L*X^2*Y*e^2*n^2)))))+(((((-512*L*X^2*e^5*n^8*ξ^4)+(512*L*X^2*e^4*n^7*ξ^3))+((19456*L*X^2*e^4*n^6*ξ^3)+(1536*L*X^2*e^3*n^6*ξ^2)))+(((15360*L*X^2*e^3*n^5*ξ^2)+(-119808*L*X^2*e^3*n^4*ξ^2))+((-512*L*X^2*e^2*n^5*ξ)+(-27648*L*X^2*e^2*n^4*ξ))))+((((-239616*L*X^2*e^2*n^3*ξ)+(-1024*L*X^2*e*n^4))+((-23552*L*X^2*e*n^3)+(-119808*L*X^2*e*n^2)))+(((-2560*L*X*Y*e^4*n^6*ξ^3)+(-1536*L*X*Y*e^3*n^5*ξ^2))+((4096*L*X*Y*e^3*n^4*ξ^2)+(4608*L*X*Y*e^2*n^4*ξ))))))+(((((8192*L*X*Y*e^2*n^3*ξ)+((3584*L*X*Y*e*n^3)+(4096*L*X*Y*e*n^2)))+(((2048*L*X*e^4*n^8*ξ^4)+(-1024*L*X*e^3*n^7*ξ^3))+((-36864*L*X*e^3*n^6*ξ^3)+(-6144*L*X*e^2*n^6*ξ^2))))+((((-36864*L*X*e^2*n^5*ξ^2)+(278528*L*X*e^2*n^4*ξ^2))+((-1024*L*X*e*n^5*ξ)+(36864*L*X*e*n^4*ξ)))+(((557056*L*X*e*n^3*ξ)+(2048*L*X*n^4))+((36864*L*X*n^3)+(278528*L*X*n^2)))))+(((((1792*L*Y^2*e^3*n^4*ξ^2)+(3584*L*Y^2*e^2*n^3*ξ))+((1792*L*Y^2*e*n^2)+(-512*L*Y*e^4*n^8*ξ^4)))+(((512*L*Y*e^3*n^7*ξ^3)+(10240*L*Y*e^3*n^6*ξ^3))+((1536*L*Y*e^2*n^6*ξ^2)+(6144*L*Y*e^2*n^5*ξ^2))))+((((-25600*L*Y*e^2*n^4*ξ^2)+(-512*L*Y*e*n^5*ξ))+((-18432*L*Y*e*n^4*ξ)+(-51200*L*Y*e*n^3*ξ)))+(((-1024*L*Y*n^4)+(-14336*L*Y*n^3))+((-25600*L*Y*n^2)+(-221184*L*e*n^4*ξ^2))))))))+(((((((-442368*L*n^3*ξ)+((-6656*X^4*e^4*n^2*w*ξ)+(4096*X^4*e^3*n^2*ξ)))+(((-6656*X^4*e^3*n*w)+(1920*X^4*e^3*t))+((4096*X^4*e^2*n)+(-3840*X^3*e^4*n^4*w*ξ^2))))+((((512*X^3*e^3*n^4*ξ^2)+(1536*X^3*e^3*n^3*w*ξ))+((704*X^3*e^3*n^2*t*ξ)+(32768*X^3*e^3*n^2*w*ξ)))+(((-2048*X^3*e^2*n^3*ξ)+(5376*X^3*e^2*n^2*w))+((-20480*X^3*e^2*n^2*ξ)+(-4160*X^3*e^2*n*t)))))+(((((32768*X^3*e^2*n*w)+(-12544*X^3*e^2*t))+((-2560*X^3*e*n^2)+(-20480*X^3*e*n)))+(((-5632*X^2*Y*e^3*n^2*w*ξ)+(5632*X^2*Y*e^2*n^2*ξ))+((-5632*X^2*Y*e^2*n*w)+(448*X^2*Y*e^2*t))))+((((5632*X^2*Y*e*n)+(-1152*X^2*e^4*n^6*w*ξ^3))+((512*X^2*e^3*n^6*ξ^3)+(2176*X^2*e^3*n^5*w*ξ^2)))+(((320*X^2*e^3*n^4*t*ξ^2)+(14464*X^2*e^3*n^4*w*ξ^2))+((-1024*X^2*e^2*n^5*ξ^2)+(1152*X^2*e^2*n^4*w*ξ))))))+(((((-8192*X^2*e^2*n^4*ξ^2)+((-1216*X^2*e^2*n^3*t*ξ)+(-9984*X^2*e^2*n^3*w*ξ)))+(((-768*X^2*e^2*n^2*t*ξ)+(-10752*X^2*e^2*n^2*w*ξ))+((-512*X^2*e*n^4*ξ)+(-2176*X^2*e*n^3*w))))+((((5120*X^2*e*n^3*ξ)+(1792*X^2*e*n^2*t))+((-24448*X^2*e*n^2*w)+(17408*X^2*e*n^2*ξ)))+(((25856*X^2*e*n*t)+(-10752*X^2*e*n*w))+((21632*X^2*e*t)+(1024*X^2*n^3)))))+(((((13312*X^2*n^2)+(17408*X^2*n))+((-2688*X*Y*e^3*n^4*w*ξ^2)+(768*X*Y*e^2*n^4*ξ^2)))+(((768*X*Y*e^2*n^3*w*ξ)+(192*X*Y*e^2*n^2*t*ξ))+((8064*X*Y*e^2*n^2*w*ξ)+(-1536*X*Y*e*n^3*ξ))))+((((3456*X*Y*e*n^2*w)+(-12288*X*Y*e*n^2*ξ))+((-2368*X*Y*e*n*t)+(8064*X*Y*e*n*w)))+(((-2048*X*Y*e*t)+(-2304*X*Y*n^2))+((-12288*X*Y*n)+(64*X*e^3*n^6*t*ξ^3)))))))+((((((3328*X*e^3*n^6*w*ξ^3)+((-2048*X*e^2*n^6*ξ^3)+(-320*X*e^2*n^5*t*ξ^2)))+(((-4864*X*e^2*n^5*w*ξ^2)+(-1536*X*e^2*n^4*t*ξ^2))+((-26368*X*e^2*n^4*w*ξ^2)+(3072*X*e*n^5*ξ^2))))+((((640*X*e*n^4*t*ξ)+(-4352*X*e*n^4*w*ξ))+((32768*X*e*n^4*ξ^2)+(2944*X*e*n^3*t*ξ)))+(((-16640*X*e*n^3*w*ξ)+(-6144*X*e*n^2*t*ξ))+((-9728*X*e*n^2*w*ξ)+(3072*X*n^4*ξ)))))+(((((-512*X*n^3*t)+(3840*X*n^3*w))+((14336*X*n^3*ξ)+(-7680*X*n^2*t)))+(((9728*X*n^2*w)+(18432*X*n^2*ξ))+((-40704*X*n*t)+(-9728*X*n*w))))+((((-6912*X*t)+(-512*Y^2*e^2*n^2*w*ξ))+((1792*Y^2*e*n^2*ξ)+(-512*Y^2*e*n*w)))+(((-672*Y^2*e*t)+(1792*Y^2*n))+((-640*Y*e^3*n^6*w*ξ^3)+(512*Y*e^2*n^6*ξ^3))))))+((((((1152*Y*e^2*n^5*w*ξ^2)+(-160*Y*e^2*n^4*t*ξ^2))+((-3968*Y*e^2*n^4*w*ξ^2)+(-1024*Y*e*n^5*ξ^2)))+(((640*Y*e*n^4*w*ξ)+(512*Y*e*n^4*ξ^2))+((32*Y*e*n^3*t*ξ)+(-12800*Y*e*n^3*w*ξ))))+((((-128*Y*e*n^2*t*ξ)+(40192*Y*e*n^2*w*ξ))+((-512*Y*n^4*ξ)+(-1152*Y*n^3*w)))+(((5120*Y*n^3*ξ)+(384*Y*n^2*t))+((-8832*Y*n^2*w)+(-9216*Y*n^2*ξ)))))+(((((7296*Y*n*t)+(40192*Y*n*w))+((1152*Y*t)+(-128*e^2*n^6*t*ξ^3)))+(((8704*e^2*n^6*w*ξ^3)+(640*e*n^5*t*ξ^2))+((-8704*e*n^5*w*ξ^2)+(512*e*n^4*t*ξ^2))))+((((136704*e*n^4*w*ξ^2)+(-1792*n^4*t*ξ))+((-17408*n^4*w*ξ)+(-55296*n^4*ξ^2)))+(((2560*n^3*t*ξ)+(196608*n^3*w*ξ))+((1536*n^2*t*ξ)+(-138240*n^2*w*ξ)))))))))

theorem CR_map {F G : Type} [CommRing F] [CommRing G] (φ : F →+* G) (e n ξ X Y t w L J H : F) :
    φ (CR e n ξ X Y t w L J H) = CR (φ e) (φ n) (φ ξ) (φ X) (φ Y) (φ t) (φ w) (φ L) (φ J) (φ H) := by
  unfold CR
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one,map_sub,map_zero]

theorem CR_read {e n ξ X Y t w L J H : K} {e₀ n₀ ξ₀ X₀ Y₀ t₀ w₀ L₀ J₀ H₀ : ResidueField O}
    (re : Reduces O e e₀) (rn : Reduces O n n₀) (rξ : Reduces O ξ ξ₀) (rX : Reduces O X X₀) (rY : Reduces O Y Y₀) (rt : Reduces O t t₀) (rw : Reduces O w w₀) (rL : Reduces O L L₀) (rJ : Reduces O J J₀) (rH : Reduces O H H₀) :
    Reduces O (CR e n ξ X Y t w L J H) (CR e₀ n₀ ξ₀ X₀ Y₀ t₀ w₀ L₀ J₀ H₀) := by
  obtain ⟨e',he,ee⟩ := re
  obtain ⟨n',hn,en⟩ := rn
  obtain ⟨ξ',hξ,eξ⟩ := rξ
  obtain ⟨X',hX,eX⟩ := rX
  obtain ⟨Y',hY,eY⟩ := rY
  obtain ⟨t',ht,et⟩ := rt
  obtain ⟨w',hw,ew⟩ := rw
  obtain ⟨L',hL,eL⟩ := rL
  obtain ⟨J',hJ,eJ⟩ := rJ
  obtain ⟨H',hH,eH⟩ := rH
  refine ⟨CR e' n' ξ' X' Y' t' w' L' J' H',?_,?_⟩
  · change O.subtype (CR e' n' ξ' X' Y' t' w' L' J' H') = _
    rw [CR_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,he,hn,hξ,hX,hY,ht,hw,hL,hJ,hH]
  · rw [CR_map,ee,en,eξ,eX,eY,et,ew,eL,eJ,eH]
variable {F : Type} [_root_.Field F]

theorem C_exact (e n ξ X Y t w L J H : F) :
    comb (e*X) (e*Y) n (e*ξ) t w L J H e =
      e*(Cx n*X+Cy n*Y+Cz n ξ t w L J H)+e^2*CR e n ξ X Y t w L J H := by
  unfold comb Cx Cy Cz CR
  dsimp only [pC,qC]
  ring

end QSR.Integration.Ord.AxisField.Lower.JointAR
