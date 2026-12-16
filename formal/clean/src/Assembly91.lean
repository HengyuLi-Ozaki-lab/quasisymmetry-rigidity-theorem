import Field91
import Slope91
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 60000000
set_option maxRecDepth 50000

def PGroup91 {F : Type} [Field F] (a w ν : F) (y : Fin 13 → F) : Prop :=
  (-5)*(y 0) + (2)*(y 1) + (5*a*w/2)*(y 12) = 0 ∧
  (3)*(y 0) + (-6)*(y 1) + (2)*(y 2) + (6*ν)*(y 6) + (-2*a*w)*(y 12) = 0 ∧
  (73/2)*(y 0) + (3)*(y 1) + (-7)*(y 2) + (2)*(y 3) + (6*ν)*(y 6) + (8*ν)*(y 7) + (3*a*w/4)*(y 12) = 0 ∧
  (-2089/8)*(y 0) + (79)*(y 1) + (5/2)*(y 2) + (-8)*(y 3) + (2)*(y 4) + (-2*ν)*(y 6) + (12*ν)*(y 7) + (10*ν)*(y 8) + (11*a*w/4)*(y 12) = 0 ∧
  (16833/16)*(y 0) + (-4937/8)*(y 1) + (579/4)*(y 2) + (3/2)*(y 3) + (-9)*(y 4) + (2)*(y 5) + (23*ν)*(y 6) + (20*ν)*(y 8) + (12*ν)*(y 9) + (-105*a*w/8)*(y 12) = 0

def Tail91 {F : Type} [Field F] (a w l ν : F) (y : Fin 13 → F) : Prop :=
  (-9*ν)*(y 0) + (2*ν)*(y 1) + (-8)*(y 6) + (-2)*(y 7) + (-23*a*ν*w/2)*(y 12) = 0 ∧
  (18*ν)*(y 0) + (-12*ν)*(y 1) + (4*ν)*(y 2) + (-18)*(y 6) + (-10)*(y 7) + (-2)*(y 8) + (37*a*ν*w/2)*(y 12) = 0 ∧
  (-55*ν/2)*(y 0) + (27*ν)*(y 1) + (-19*ν)*(y 2) + (6*ν)*(y 3) + (5)*(y 6) + (-26)*(y 7) + (-12)*(y 8) + (-2)*(y 9) + (-147*a*ν*w/4)*(y 12) = 0 ∧
  (229*ν/2)*(y 0) + (-42*ν)*(y 1) + (45*ν)*(y 2) + (-30*ν)*(y 3) + (8*ν)*(y 4) + (-19/2)*(y 6) + (12)*(y 7) + (-35)*(y 8) + (-14)*(y 9) + (-2)*(y 10) + (157*a*ν*w/4)*(y 12) = 0 ∧
  (115/4)*(y 0) + (-35/2)*(y 1) + (14/3)*(y 2) + (17*ν)*(y 6) + (2*ν)*(y 7) + (2)*(y 11) + (-2*a*l*ν + 119*a*w/24)*(y 12) = 0 ∧
  (38/3)*(y 0) + (40)*(y 1) + (-125/6)*(y 2) + (14/3)*(y 3) + (27*ν/2)*(y 6) + (77*ν/3)*(y 7) + (2*ν)*(y 8) + (1/2)*(y 11) + (-a*l*ν/2 + 103*a*w/8)*(y 12) = 0 ∧
  (-6329/12)*(y 0) + (751/12)*(y 1) + (191/4)*(y 2) + (-145/6)*(y 3) + (14/3)*(y 4) + (100*ν/3)*(y 6) + (35*ν)*(y 7) + (103*ν/3)*(y 8) + (2*ν)*(y 9) + (-7/2)*(y 11) + (7*a*l*ν/2 - 1057*a*w/16)*(y 12) = 0 ∧
  (101503/32)*(y 0) + (-31409/24)*(y 1) + (1399/8)*(y 2) + (52)*(y 3) + (-55/2)*(y 4) + (14/3)*(y 5) + (-605*ν/6)*(y 6) + (103*ν/2)*(y 7) + (385*ν/6)*(y 8) + (43*ν)*(y 9) + (2*ν)*(y 10) + (37/4)*(y 11) + (-37*a*l*ν/4 + 3279*a*w/16)*(y 12) = 0

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η σ : K}

variable {co : ConstantsIn O} {w v p : ResidueField O} {y : Fin 13 → ResidueField O}

theorem p_rows91 (rows : FieldRows h r) (obs : Observation90 h O co w v η p σ y) :
    PGroup91 (putConstant co (m.a:ℂ)) w p y := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨st,hw₀,hu,_,g,_,nx,_,_,s,sy,bd,centre,hy,nv,hν,ns,ss,divs,_⟩ := obs
  have slots := cap89 h r co st g (as_member hw₀) (as_member hu) sy bd
  obtain ⟨pc,_,v_d,v_f,v_z,v_M,v_L,v_U,v_p,v_q,v_r,v_N,v_T,v_V⟩ := centre
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have eq := v_p.add (two.mul hy)
  rw [mul_zero,add_zero] at eq
  have ident : pc = p := eq.unique hν
  subst pc
  have en : yJet89 h 1 = nu90 h - 2*Y90 h := by rw [nu90,add_sub_cancel_right]
  have hp := Variation91.fixed σ v_p
  have hY := Variation91.fixed σ hy
  have aw : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize (m.a:ℂ)
  have ha := Variation91.fixed σ aw
  have hw := Variation91.fixed σ hw₀
  have hee : Variation91 O σ (eps83 h) 0 0 (y 12) :=
    ⟨s.es,Reduces.zero O,by rw [sub_zero];exact divs 12⟩
  have der (v : Term55) : read55 h r (.der v) = δ (read55 h r v) := rfl
  have pz := (rows84 h r rows).1
  have hd : Variation91 O σ (xJet89 h 1) (cd90 (Y90 h) (nu90 h)) (1/2) (y 0) :=
    ⟨v_d,cd_red90 hy hν,divs 0⟩
  have hf : Variation91 O σ (xJet89 h 2) (cf90 (Y90 h) (nu90 h)) (1/4-p^2) (y 1) :=
    ⟨v_f,cf_red90 hy hν,divs 1⟩
  have hz : Variation91 O σ (xJet89 h 3) (cz90 (Y90 h) (nu90 h)) (p^2+1/8) (y 2) :=
    ⟨v_z,cz_red90 hy hν,divs 2⟩
  have hM : Variation91 O σ (xJet89 h 4) (cM90 (Y90 h) (nu90 h)) (p^4-2*p^2+1/16) (y 3) :=
    ⟨v_M,cM_red90 hy hν,divs 3⟩
  have hL : Variation91 O σ (xJet89 h 5) (cL90 (Y90 h) (nu90 h)) (-7*p^4+11*p^2/4+1/32) (y 4) :=
    ⟨v_L,cL_red90 hy hν,divs 4⟩
  have hU : Variation91 O σ (xJet89 h 6) (cU90 (Y90 h) (nu90 h)) (-p^6+159*p^4/4-69*p^2/16+1/64) (y 5) :=
    ⟨v_U,cU_red90 hy hν,divs 5⟩
  have hq : Variation91 O σ (yJet89 h 2) (cq90 (Y90 h) (nu90 h)) (-3*p) (y 6) :=
    ⟨v_q,cq_red90 hy hν,divs 6⟩
  have hr : Variation91 O σ (yJet89 h 3) (cr90 (Y90 h) (nu90 h)) (-p^3+7*p) (y 7) :=
    ⟨v_r,cr_red90 hy hν,divs 7⟩
  have hN : Variation91 O σ (yJet89 h 4) (cN90 (Y90 h) (nu90 h)) (15*p^3-15*p) (y 8) :=
    ⟨v_N,cN_red90 hy hν,divs 8⟩
  have hT : Variation91 O σ (yJet89 h 5) (cT90 (Y90 h) (nu90 h)) (p^5-122*p^3+31*p) (y 9) :=
    ⟨v_T,cT_red90 hy hν,divs 9⟩
  have hV : Variation91 O σ (yJet89 h 6) (cV90 (Y90 h) (nu90 h)) (-63*p^5+756*p^3-63*p) (y 10) :=
    ⟨v_V,cV_red90 hy hν,divs 10⟩
  obtain ⟨ZP0,shiftP0,lowP0⟩ := transfer91P0 h r co st s.bs nx slots pz
  have rP0 := linear91P0 (y:=y) nv en hd hf hp hq hee ha hw hY shiftP0 lowP0
  obtain ⟨ZP1,shiftP1,lowP1⟩ := transfer91P1 h r co st s.bs nx slots (by simp only [der,pz,map_zero])
  have rP1 := linear91P1 (y:=y) nv en hd hf hz hp hq hr hee ha hw hY shiftP1 lowP1
  obtain ⟨ZP2,shiftP2,lowP2⟩ := transfer91P2 h r co st s.bs nx slots (by simp only [der,pz,map_zero])
  have rP2 := linear91P2 (y:=y) nv en hd hf hz hM hp hq hr hN hee ha hw hY shiftP2 lowP2
  obtain ⟨ZP3,shiftP3,lowP3⟩ := transfer91P3 h r co st s.bs nx slots (by simp only [der,pz,map_zero])
  have rP3 := linear91P3 (y:=y) nv en hd hf hz hM hL hp hq hr hN hT hee ha hw hY shiftP3 lowP3
  obtain ⟨ZP4,shiftP4,lowP4⟩ := transfer91P4 h r co st s.bs nx slots (by simp only [der,pz,map_zero])
  have rP4 := linear91P4 (y:=y) nv en hd hf hz hM hL hU hp hq hr hN hT hV hee ha hw hY shiftP4 lowP4
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination rP0
  · linear_combination rP1
  · linear_combination rP2
  · linear_combination rP3
  · linear_combination rP4

theorem measured_tail91 (rows : FieldRows h r) (sel : Selected80 h 3) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K)
      (p : ResidueField O) (σ : K) (y : Fin 13 → ResidueField O),
      Observation90 h O co w v η p σ y ∧ PGroup91 (putConstant co (m.a:ℂ)) w p y ∧
        ¬ Tail91 (putConstant co (m.a:ℂ)) w (putConstant co (m.lam:ℂ)) p y := by
  obtain ⟨O,co,w,v,η,p,σ,y,obs,denied⟩ := measured_obstruction90 h r rows sel
  have heads := p_rows91 h r rows obs
  refine ⟨O,co,w,v,η,p,σ,y,obs,heads,?_⟩
  intro tail
  obtain ⟨e0,e1,e2,e3,e4⟩ := heads
  exact denied ⟨e0,e1,e2,e3,e4,tail⟩

end QSR.Integration.Ord.AxisField.Lower
