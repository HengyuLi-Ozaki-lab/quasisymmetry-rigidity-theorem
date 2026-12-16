import Field89
import Carry89
import CheckPH89
import CheckG89
import CheckD89
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

def Centre89 (O : ValuationSubring K) : Prop :=
  ∃ p : ResidueField O, 2*p^2=1 ∧
    Reduces O (xJet89 h 1) (1/2) ∧
    Reduces O (xJet89 h 2) (1/4-p^2) ∧
    Reduces O (xJet89 h 3) (p^2+1/8) ∧
    Reduces O (xJet89 h 4) (p^4-2*p^2+1/16) ∧
    Reduces O (xJet89 h 5) (-7*p^4+11*p^2/4+1/32) ∧
    Reduces O (xJet89 h 6) (-p^6+159*p^4/4-69*p^2/16+1/64) ∧
    Reduces O (yJet89 h 1) (p) ∧
    Reduces O (yJet89 h 2) (-3*p) ∧
    Reduces O (yJet89 h 3) (-p^3+7*p) ∧
    Reduces O (yJet89 h 4) (15*p^3-15*p) ∧
    Reduces O (yJet89 h 5) (p^5-122*p^3+31*p) ∧
    Reduces O (yJet89 h 6) (-63*p^5+756*p^3-63*p)

theorem centred89 (rows : FieldRows h r) (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (nx : X h ≠ 0) (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    (s : Speed83 h O η (eps83 h)) (sy : Reduces O (vt83 h 0) 0)
    (bd : ∀ i, i≤6 → PairBound84 h O (eps83 h) i) :
    Centre89 h O := by
  letI : CharZero (ResidueField O) := co.characteristic
  have slots := cap89 h r co st g hw hu sy bd
  have red {v : K} (mem : v ∈ O) : ∃ w, Reduces O v w := ⟨_,Reduces.self (⟨_,mem⟩ : O)⟩
  obtain ⟨Pz,Hz,Gz⟩ := rows84 h r rows
  have der (v : Term55) : read55 h r (.der v) = δ (read55 h r v) := rfl
  have rx := first89 h r nx (O:=O)
  obtain ⟨d₀,h_d⟩ := red (integral89 h co (bd 1 (by decide))).1
  have rd := h_d
  rw [← slot_x89 h r nx (i:=1) (by decide)] at rd
  obtain ⟨f₀,h_f⟩ := red (integral89 h co (bd 2 (by decide))).1
  have rf := h_f
  rw [← slot_x89 h r nx (i:=2) (by decide)] at rf
  obtain ⟨z₀,h_z⟩ := red (integral89 h co (bd 3 (by decide))).1
  have rz := h_z
  rw [← slot_x89 h r nx (i:=3) (by decide)] at rz
  obtain ⟨M₀,h_M⟩ := red (integral89 h co (bd 4 (by decide))).1
  have rM := h_M
  rw [← slot_x89 h r nx (i:=4) (by decide)] at rM
  obtain ⟨L₀,h_L⟩ := red (integral89 h co (bd 5 (by decide))).1
  have rL := h_L
  rw [← slot_x89 h r nx (i:=5) (by decide)] at rL
  obtain ⟨U₀,h_U⟩ := red (integral89 h co (bd 6 (by decide))).1
  have rU := h_U
  rw [← slot_x89 h r nx (i:=6) (by decide)] at rU
  obtain ⟨p₀,h_p⟩ := red (integral89 h co (bd 1 (by decide))).2
  have rp := h_p
  rw [← slot_y89 h r nx (i:=1) (by decide)] at rp
  obtain ⟨q₀,h_q⟩ := red (integral89 h co (bd 2 (by decide))).2
  have rq := h_q
  rw [← slot_y89 h r nx (i:=2) (by decide)] at rq
  obtain ⟨r₀,h_r⟩ := red (integral89 h co (bd 3 (by decide))).2
  have rr := h_r
  rw [← slot_y89 h r nx (i:=3) (by decide)] at rr
  obtain ⟨N₀,h_N⟩ := red (integral89 h co (bd 4 (by decide))).2
  have rN := h_N
  rw [← slot_y89 h r nx (i:=4) (by decide)] at rN
  obtain ⟨T₀,h_T⟩ := red (integral89 h co (bd 5 (by decide))).2
  have rT := h_T
  rw [← slot_y89 h r nx (i:=5) (by decide)] at rT
  obtain ⟨V₀,h_V⟩ := red (integral89 h co (bd 6 (by decide))).2
  have rV := h_V
  rw [← slot_y89 h r nx (i:=6) (by decide)] at rV
  have zeroP0 := transfer89 h r co st s.bs slots (row:=P81)
    Pz support89P0
  rw [read89P0] at zeroP0
  have eqP0 := carry89P0 rx rd rf rp zeroP0
  have zeroP1 := transfer89 h r co st s.bs slots (row:=P81.der)
    (by simp only [der,Pz,map_zero]) support89P1
  rw [read89P1] at zeroP1
  have eqP1 := carry89P1 rx rd rf rz rp rq zeroP1
  have zeroP2 := transfer89 h r co st s.bs slots (row:=P81.der.der)
    (by simp only [der,Pz,map_zero]) support89P2
  rw [read89P2] at zeroP2
  have eqP2 := carry89P2 rx rd rf rz rM rp rq rr zeroP2
  have zeroP3 := transfer89 h r co st s.bs slots (row:=P81.der.der.der)
    (by simp only [der,Pz,map_zero]) support89P3
  rw [read89P3] at zeroP3
  have eqP3 := carry89P3 rx rd rf rz rM rL rp rq rr rN zeroP3
  have zeroP4 := transfer89 h r co st s.bs slots (row:=P81.der.der.der.der)
    (by simp only [der,Pz,map_zero]) support89P4
  rw [read89P4] at zeroP4
  have eqP4 := carry89P4 rx rd rf rz rM rL rU rp rq rr rN rT zeroP4
  have zeroH0 := transfer89 h r co st s.bs slots (row:=H81)
    Hz support89H0
  rw [read89H0] at zeroH0
  have eqH0 := carry89H0 rx rd rf rp rq rr zeroH0
  have zeroH1 := transfer89 h r co st s.bs slots (row:=H81.der)
    (by simp only [der,Hz,map_zero]) support89H1
  rw [read89H1] at zeroH1
  have eqH1 := carry89H1 rx rd rf rz rp rq rr rN zeroH1
  have zeroH2 := transfer89 h r co st s.bs slots (row:=H81.der.der)
    (by simp only [der,Hz,map_zero]) support89H2
  rw [read89H2] at zeroH2
  have eqH2 := carry89H2 rx rd rf rz rM rp rq rr rN rT zeroH2
  have zeroH3 := transfer89 h r co st s.bs slots (row:=H81.der.der.der)
    (by simp only [der,Hz,map_zero]) support89H3
  rw [read89H3] at zeroH3
  have eqH3 := carry89H3 rx rd rf rz rM rL rp rq rr rN rT rV zeroH3
  have zeroG0 := transfer89 h r co st s.bs slots (row:=G81)
    Gz support89G0
  rw [read89G0] at zeroG0
  have eqG0 := carry89G0 rx rd rf rz rp rq rr zeroG0
  have zeroG1 := transfer89 h r co st s.bs slots (row:=G81.der)
    (by simp only [der,Gz,map_zero]) support89G1
  rw [read89G1] at zeroG1
  have eqG1 := carry89G1 rx rd rf rz rM rp rq rr rN zeroG1
  have zeroG2 := transfer89 h r co st s.bs slots (row:=G81.der.der)
    (by simp only [der,Gz,map_zero]) support89G2
  rw [read89G2] at zeroG2
  have eqG2 := carry89G2 rx rd rf rz rM rL rp rq rr rN rT zeroG2
  have zeroG3 := transfer89 h r co st s.bs slots (row:=G81.der.der.der)
    (by simp only [der,Gz,map_zero]) support89G3
  rw [read89G3] at zeroG3
  have eqG3 := carry89G3 rx rd rf rz rM rL rU rp rq rr rN rT rV zeroG3
  obtain ⟨sp,e_d,e_f,e_z,e_M,e_L,e_U,e_q,e_r,e_N,e_T,e_V⟩ := centre_principal87
    eqP0 eqP1 eqP2 eqP3 eqP4 eqH0 eqH1 eqH2 eqH3 eqG0 eqG1 eqG2 eqG3
  refine ⟨p₀,sp,?_,?_,?_,?_,?_,?_,h_p,?_,?_,?_,?_,?_⟩
  · rwa [e_d] at h_d
  · rwa [e_f] at h_f
  · rwa [e_z] at h_z
  · rwa [e_M] at h_M
  · rwa [e_L] at h_L
  · rwa [e_U] at h_U
  · rwa [e_q] at h_q
  · rwa [e_r] at h_r
  · rwa [e_N] at h_N
  · rwa [e_T] at h_T
  · rwa [e_V] at h_V

theorem measured_centre89 (rows : FieldRows h r) (sel : Selected80 h 3) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 3 ∧
      Speed83 h O η (eps83 h) ∧ Reduces O (vt83 h 0) 0 ∧
      (∀ i, i≤6 → PairBound84 h O (eps83 h) i) ∧ Centre89 h O := by
  obtain ⟨O,co,w,v,η,st,hw,hu,ind,g,vert,nx,sm,fast,s,sy,bd⟩ := measured_six88 h r rows sel
  exact ⟨O,co,w,v,η,st,hw,hu,ind,g,vert,nx,sm,fast,s,sy,bd,
    centred89 h r rows co st nx g (as_member hw) (as_member hu) s sy bd⟩

end QSR.Integration.Ord.AxisField.Lower
