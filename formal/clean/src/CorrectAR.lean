import RateMoneyAR
import RateSlopeAR
import PhysicalAR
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


variable {z T W L J ξ x y p₀ E : K}
variable {l j i a c₀ d ρ : ResidueField O}

theorem correct (co : ConstantsIn O) (g : Tangent69 h O η)
    (mp : p₀∈intrinsic h) (mz : z∈intrinsic h) (me : E∈intrinsic h)
    (mt : T∈intrinsic h) (mw : W∈intrinsic h) (ml : L∈intrinsic h)
    (rp : Reduces O p₀ (-2)) (rz : Reduces O z n) (rt : Reduces O T t)
    (rw : Reduces O W w) (rl : Reduces O L l) (rj : Reduces O J j)
    (rr : Reduces O ξ ρ) (rx : Reduces O x (leadX n t w ρ l j)) (ry : Reduces O y (leadY n t w ρ l j))
    (rd : Reduces O (δ W) (corrW t w l a))
    (de : δ η= -p₀) (dt : η*δ T=(2-p₀)*T) (dl : η*δ L=2*(p₀-2)*L)
    (dE : η*δ E=(2-z)*E) (he : E=4*z+4*z^2*(η*ξ))
    (ex : p₀= -2+η*x) (ey : η*δ p₀=η*y)
    (pm : Pair74 h O η 1 (resP n t w ρ l j i a c₀ d) (dotP n t w ρ l j i a c₀ d))
    (rm : Reduces O ((eqM2g p₀ z E (η*δ z)/η-mu z T W L)/η) (resP n t w ρ l j i a c₀ d))
    (rh : Reduces O ((rawH p₀ z E (η*δ p₀) (η*δ (η*δ p₀)) (η*δ z) (η*δ (η*δ z))/η-
      MixedAK.h0 z T W L)/η) (resH n t w ρ l j i a c₀ d))
    (rg : Reduces O ((rawG p₀ z E (η*δ p₀) (η*δ (η*δ p₀)) (η*δ z) (η*δ (η*δ z))/η-
      b0 z T W L J)/η) (resG n t w ρ l j i a c₀ d)) :
    Reduces O ((η*δ z-z*(2-z))/η) (corrZ n t w ρ l) ∧
    Reduces O ((md p₀ z E (η*δ p₀) (η*δ z) (η*δ (η*δ z))/η-dm z T W L)/η)
      (flowM n t w l (leadX n t w ρ l j) (corrZ n t w ρ l) (corrW t w l a)
        (resP n t w ρ l j i a c₀ d) (dotP n t w ρ l j i a c₀ d)) ∧
    Reduces O ((eqQ2g p₀ z E (η*δ p₀) (η*δ (η*δ p₀))/η-qu z T)/η)
      (obsQ n t w ρ l j i a c₀ d) ∧
    Reduces O ((eqB2g p₀ z E (η*δ p₀)/η-bu z T W L J)/η)
      (obsB n t w ρ l j i a c₀ d) := by
  letI : CharZero (ResidueField O) := co.characteristic
  let r := (eqM2g p₀ z E (η*δ z)/η-mu z T W L)/η
  let v := (rawH p₀ z E (η*δ p₀) (η*δ (η*δ p₀)) (η*δ z) (η*δ (η*δ z))/η-MixedAK.h0 z T W L)/η
  let f := (rawG p₀ z E (η*δ p₀) (η*δ (η*δ p₀)) (η*δ z) (η*δ (η*δ z))/η-b0 z T W L J)/η
  let Z := (η*δ z-z*(2-z))/η
  let q' := (eqQ2g p₀ z E (η*δ p₀) (η*δ (η*δ p₀))/η-qu z T)/η
  have mr : r∈intrinsic h := by
    have mk := mul_mem g.inside (intrinsic_stable h _ mz)
    have mm : eqM2g p₀ z E (η*δ z)∈intrinsic h :=
      sub_mem (add_mem (add_mem (sub_mem (mul_mem (ofNat_mem _ 4) mk) (mul_mem me mp))
        (mul_mem (ofNat_mem _ 4) (pow_mem mz 2))) (mul_mem (mul_mem (ofNat_mem _ 4) mz) mp))
        (mul_mem (ofNat_mem _ 8) mz)
    have mμ : mu z T W L∈intrinsic h := add_mem
      (sub_mem (mul_mem (mul_mem (neg_mem (ofNat_mem _ 128)) ml) mz)
        (mul_mem mt (add_mem mz (ofNat_mem _ 6))))
      (mul_mem mw (sub_mem (mul_mem (ofNat_mem _ 10) mz) (ofNat_mem _ 20)))
    exact div_mem (sub_mem (div_mem mm g.inside) mμ) g.inside
  have dm₀ := rateApply g mr rm pm
  have em : eqM2g p₀ z E (η*δ z)/η=mu z T W L+η*r := centered g.ne rfl
  have z₁ : Reduces O Z (corrZ n t w ρ l) := by
    dsimp only [Z]
    rw [centerZ g.ne he em]
    have four : Reduces O 4 4 := by simpa using num O 4
    convert (((rz.pow 2).mul rr).mul rp).add
      (((muVal_read rz rt rw rl).add (g.tiny.mul rm)).div four (by norm_num)) using 1
    unfold corrZ
    ring
  have sz : η*δ z=z*(2-z)+η*Z := centered g.ne rfl
  have hdm := diffM g.ne de dE em (slopeM g.ne sz dt dl ex) ex
  obtain ⟨dm₁,dq₁,db₁⟩ := flow_Read (q:=q') (Q:=obsQ n t w ρ l j i a c₀ d) co
    rz rt rw rl rj rx ry z₁ rd rm dm₀ rh rg rp g.tiny
  have hH : rawH p₀ z E (η*δ p₀) (η*δ (η*δ p₀)) (η*δ z) (η*δ (η*δ z))/η=
      MixedAK.h0 z T W L+η*v := centered g.ne rfl
  have hG : rawG p₀ z E (η*δ p₀) (η*δ (η*δ p₀)) (η*δ z) (η*δ (η*δ z))/η=
      MixedAK.b0 z T W L J+η*f := centered g.ne rfl
  have hQ : eqQ2g p₀ z E (η*δ p₀) (η*δ (η*δ p₀))/η=qu z T+η*q' := centered g.ne rfl
  have eqQ := cutH g.ne em hdm hH
  have q₂ : Reduces O q' (obsQ n t w ρ l j i a c₀ d) := by
    dsimp only [q']
    rw [eqQ]
    exact dq₁
  refine ⟨z₁,?_,q₂,?_⟩
  · rw [hdm,add_sub_cancel_left,mul_div_cancel_left₀ _ g.ne]
    exact dm₁
  · rw [cutG g.ne ex ey em hH hG hQ]
    exact db₁ q₂

end QSR.Integration.Ord.AxisField.Lower.JointAR
