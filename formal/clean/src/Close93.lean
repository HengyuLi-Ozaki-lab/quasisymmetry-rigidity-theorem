import Assembly92
import Field93
import Slope93
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 250000000
set_option maxRecDepth 50000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η σ : K}

structure Tests93 : Prop where
  support93G0 : check89 5 (runCode (rem89 4 24 G81 face93G0)) = true
  support93G1 : check89 6 (runCode (rem89 5 48 G81.der face93G1)) = true
  support93G2 : check89 7 (runCode (rem89 6 24 G81.der.der face93G2)) = true
  support93G3 : check89 8 (runCode (rem89 7 48 G81.der.der.der face93G3)) = true

variable {co : ConstantsIn O} {w v p : ResidueField O} {y : Fin 13 → ResidueField O}

theorem g_rows93 (cert : Tests93) (rows : FieldRows h r) (obs : Observation90 h O co w v η p σ y) :
    GGroup92 (putConstant co (m.a:ℂ)) w (putConstant co (m.lam:ℂ)) p y := by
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
  have pz := (rows84 h r rows).2.2
  obtain ⟨zZ,zR,zD⟩ := constants93 h r co hw₀ s.bs
  have hZ := Variation91.fixed σ zZ
  have hR := Variation91.fixed σ zR
  have hD := Variation91.fixed σ zD
  have cl : Reduces O (read55 h r (.atom 4)) (putConstant co (m.lam:ℂ)) := co.specialize (m.lam:ℂ)
  have c8 : Reduces O (read55 h r (.atom 8)) (putConstant co (r.p₂ 2:ℂ)) := co.specialize (r.p₂ 2:ℂ)
  have hl := Variation91.fixed σ cl
  have hp8 := Variation91.fixed σ c8
  have hC : Reduces O (((nu90 h)^2-(1+(Y90 h)^2)/2)/σ) (y 11) := divs 11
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
  obtain ⟨ZG0,shiftG0,lowG0⟩ := transfer93G0 h r cert.support93G0 co st s.bs nx slots pz
  have rG0 := linear93G0 (y:=y) hν hC nv en hd hf hz hp hq hr hee ha hw hY hZ hR hD hl shiftG0 lowG0
  obtain ⟨ZG1,shiftG1,lowG1⟩ := transfer93G1 h r cert.support93G1 co st s.bs nx slots (by simp only [der,pz,map_zero])
  have rG1 := linear93G1 (y:=y) hν hC nv en hd hf hz hM hp hq hr hN hee ha hw hY hZ hR hD hl shiftG1 lowG1
  obtain ⟨ZG2,shiftG2,lowG2⟩ := transfer93G2 h r cert.support93G2 co st s.bs nx slots (by simp only [der,pz,map_zero])
  have rG2 := linear93G2 (y:=y) hν hC nv en hd hf hz hM hL hp hq hr hN hT hee ha hw hY hZ hR hD hp8 hl shiftG2 lowG2
  obtain ⟨ZG3,shiftG3,lowG3⟩ := transfer93G3 h r cert.support93G3 co st s.bs nx slots (by simp only [der,pz,map_zero])
  have rG3 := linear93G3 (y:=y) hν hC nv en hd hf hz hM hL hU hp hq hr hN hT hV hee ha hw hY hZ hR hD hp8 hl shiftG3 lowG3
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination rG0
  · linear_combination rG1
  · linear_combination rG2
  · linear_combination rG3

theorem radial_test93 (cert : Tests93) (rows : FieldRows h r) (sel : Selected80 h 3) : False := by
  obtain ⟨O,co,w,v,η,p,σ,y,obs,_,_,denied⟩ := measured_g92 h r rows sel
  exact denied (g_rows93 h r cert rows obs)

end QSR.Integration.Ord.AxisField.Lower
