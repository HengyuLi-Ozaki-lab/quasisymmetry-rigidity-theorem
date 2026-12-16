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

noncomputable def Qx {F : Type} [CommRing F] (n : F) := ((32)+(-8*n))

theorem Qx_map {F G : Type} [CommRing F] [CommRing G] (φ : F →+* G) (n : F) :
    φ (Qx n) = Qx (φ n) := by
  unfold Qx
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one,map_sub,map_zero]

theorem Qx_read {n : K} {n₀ : ResidueField O}
    (rn : Reduces O n n₀) :
    Reduces O (Qx n) (Qx n₀) := by
  obtain ⟨n',hn,en⟩ := rn
  refine ⟨Qx n',?_,?_⟩
  · change O.subtype (Qx n') = _
    rw [Qx_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,hn]
  · rw [Qx_map,en]
noncomputable def Qy {F : Type} [CommRing F] (n : F) := ((4*n)+(-24))

theorem Qy_map {F G : Type} [CommRing F] [CommRing G] (φ : F →+* G) (n : F) :
    φ (Qy n) = Qy (φ n) := by
  unfold Qy
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one,map_sub,map_zero]

theorem Qy_read {n : K} {n₀ : ResidueField O}
    (rn : Reduces O n n₀) :
    Reduces O (Qy n) (Qy n₀) := by
  obtain ⟨n',hn,en⟩ := rn
  refine ⟨Qy n',?_,?_⟩
  · change O.subtype (Qy n') = _
    rw [Qy_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,hn]
  · rw [Qy_map,en]
noncomputable def Qz {F : Type} [CommRing F] (n ξ : F) := (0)
noncomputable def QR {F : Type} [CommRing F] (e n ξ X Y : F) := (((8*X^3*e)+((-4*X^2*e*n^2*ξ)+(4*X^2*n)))+(((-32*X^2)+(16*X*Y))+((16*X*n^2*ξ)+(-4*Y*n^2*ξ))))

theorem QR_map {F G : Type} [CommRing F] [CommRing G] (φ : F →+* G) (e n ξ X Y : F) :
    φ (QR e n ξ X Y) = QR (φ e) (φ n) (φ ξ) (φ X) (φ Y) := by
  unfold QR
  simp only [map_mul,map_add,map_neg,map_pow,map_ofNat,map_one,map_sub,map_zero]

theorem QR_read {e n ξ X Y : K} {e₀ n₀ ξ₀ X₀ Y₀ : ResidueField O}
    (re : Reduces O e e₀) (rn : Reduces O n n₀) (rξ : Reduces O ξ ξ₀) (rX : Reduces O X X₀) (rY : Reduces O Y Y₀) :
    Reduces O (QR e n ξ X Y) (QR e₀ n₀ ξ₀ X₀ Y₀) := by
  obtain ⟨e',he,ee⟩ := re
  obtain ⟨n',hn,en⟩ := rn
  obtain ⟨ξ',hξ,eξ⟩ := rξ
  obtain ⟨X',hX,eX⟩ := rX
  obtain ⟨Y',hY,eY⟩ := rY
  refine ⟨QR e' n' ξ' X' Y',?_,?_⟩
  · change O.subtype (QR e' n' ξ' X' Y') = _
    rw [QR_map]
    simp only [show ∀ a : O, O.subtype a = (a:K) from fun _ => rfl,he,hn,hξ,hX,hY]
  · rw [QR_map,ee,en,eξ,eX,eY]
variable {F : Type} [_root_.Field F]

theorem Q_exact (e n ξ X Y V : F) :
    eqQ2g (-2+e*X) n (4*n+4*n^2*(e*ξ)) (e*Y) V =
      4*V+e*(Qx n*X+Qy n*Y+Qz n ξ)+e^2*QR e n ξ X Y := by
  unfold eqQ2g Qx Qy Qz QR
  ring

end QSR.Integration.Ord.AxisField.Lower.JointAR
