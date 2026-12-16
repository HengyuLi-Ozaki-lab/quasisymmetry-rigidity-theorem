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

noncomputable def Bx {F : Type} [CommRing F] (n : F) := ((-8*n^2)+((-96*n)+(96)))

theorem Bx_map {F G : Type} [CommRing F] [CommRing G] (φ : F →+* G) (n : F) :
    φ (Bx n) = Bx (φ n) := by
  unfold Bx
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one,map_sub,map_zero]

theorem Bx_read {n : K} {n₀ : ResidueField O}
    (rn : Reduces O n n₀) :
    Reduces O (Bx n) (Bx n₀) := by
  obtain ⟨n',hn,en⟩ := rn
  refine ⟨Bx n',?_,?_⟩
  · change O.subtype (Bx n') = _
    rw [Bx_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,hn]
  · rw [Bx_map,en]
noncomputable def By {F : Type} [CommRing F] (n : F) := ((4*n^2)+((24*n)+(-48)))

theorem By_map {F G : Type} [CommRing F] [CommRing G] (φ : F →+* G) (n : F) :
    φ (By n) = By (φ n) := by
  unfold By
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one,map_sub,map_zero]

theorem By_read {n : K} {n₀ : ResidueField O}
    (rn : Reduces O n n₀) :
    Reduces O (By n) (By n₀) := by
  obtain ⟨n',hn,en⟩ := rn
  refine ⟨By n',?_,?_⟩
  · change O.subtype (By n') = _
    rw [By_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,hn]
  · rw [By_map,en]
noncomputable def Bz {F : Type} [CommRing F] (n ξ : F) := (-288*n^2*ξ)
noncomputable def BR {F : Type} [CommRing F] (e n ξ X Y : F) := (((((8*X^4*e^2)+(-4*X^3*e^2*n^2*ξ))+((-4*X^3*e*n)+(-80*X^3*e)))+(((16*X^2*Y*e)+(-4*X^2*e*n^3*ξ))+((8*X^2*e*n^2*ξ)+((4*X^2*n^2)+(40*X^2*n)))))+((((112*X^2)+(-4*X*Y*e*n^2*ξ))+((-4*X*Y*n)+(-72*X*Y)))+(((16*X*n^3*ξ)+(80*X*n^2*ξ))+((8*Y^2)+((-4*Y*n^3*ξ)+(8*Y*n^2*ξ))))))

theorem BR_map {F G : Type} [CommRing F] [CommRing G] (φ : F →+* G) (e n ξ X Y : F) :
    φ (BR e n ξ X Y) = BR (φ e) (φ n) (φ ξ) (φ X) (φ Y) := by
  unfold BR
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one,map_sub,map_zero]

theorem BR_read {e n ξ X Y : K} {e₀ n₀ ξ₀ X₀ Y₀ : ResidueField O}
    (re : Reduces O e e₀) (rn : Reduces O n n₀) (rξ : Reduces O ξ ξ₀) (rX : Reduces O X X₀) (rY : Reduces O Y Y₀) :
    Reduces O (BR e n ξ X Y) (BR e₀ n₀ ξ₀ X₀ Y₀) := by
  obtain ⟨e',he,ee⟩ := re
  obtain ⟨n',hn,en⟩ := rn
  obtain ⟨ξ',hξ,eξ⟩ := rξ
  obtain ⟨X',hX,eX⟩ := rX
  obtain ⟨Y',hY,eY⟩ := rY
  refine ⟨BR e' n' ξ' X' Y',?_,?_⟩
  · change O.subtype (BR e' n' ξ' X' Y') = _
    rw [BR_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,he,hn,hξ,hX,hY]
  · rw [BR_map,ee,en,eξ,eX,eY]
variable {F : Type} [_root_.Field F]

theorem B_exact (e n ξ X Y : F) :
    eqB2g (-2+e*X) n (4*n+4*n^2*(e*ξ)) (e*Y) =
      e*(Bx n*X+By n*Y+Bz n ξ)+e^2*BR e n ξ X Y := by
  unfold eqB2g Bx By Bz BR
  ring

end QSR.Integration.Ord.AxisField.Lower.JointAR
