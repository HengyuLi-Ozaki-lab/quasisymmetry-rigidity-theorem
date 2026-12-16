import ObsAG
import LimitsAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem deriveFourth (co : ConstantsIn O) (g : Tangent69 h O (X h)⁻¹)
    (mz : z2g h s∈intrinsic h) (a : Chart h O s) : Fourth h O s := by
  unfold Fourth
  intro x H A E R nr wx wm we wd wa
  let η := (X h)⁻¹
  let y := originY h
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mX := low (first_coords h).2.2.2
  have mp : P h∈intrinsic h :=
    mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ mX)
  have mN : centre h s ∈ intrinsic h :=
    add_mem mp (mul_mem (mul_mem (inv_mem mz) g.inside) (intrinsic_stable h _ mz))
  have me : E∈intrinsic h :=
    mul_mem (mul_mem ((intrinsic h).algebraMap_mem s) (mul_mem g.inside
      (pow_mem (intrinsic_jets h 0).1 2))) (inv_mem mz)
  have md : H∈intrinsic h := sub_mem me (mul_mem (ofNat_mem (intrinsic h) 4) mN)
  have mx : x∈intrinsic h := add_mem mp (ofNat_mem (intrinsic h) 2)
  have my : y∈intrinsic h := sub_mem (mul_mem g.inside (intrinsic_stable h _ mp))
    (mul_mem (ofNat_mem (intrinsic h) 2) mx)
  have wa' : A/R∈O := by
    rcases O.mem_or_inv_mem R with k|k
    · have q := O.toSubring.mul_mem wa k
      rwa [sq,←div_div,div_mul_cancel₀ _ nr] at q
    · rw [div_eq_mul_inv]
      exact O.toSubring.mul_mem (as_member a.redA) k
  have wx' : x^3/R∈O := by
    rw [pow_succ,←div_mul_eq_mul_div]
    exact O.toSubring.mul_mem wx (as_member a.redX)
  have wy : y/R∈O := (project co a R wa' wd wx' wm).1
  have px : x-2=P h := by dsimp only [x,originX];ring
  have nH : (E-H)/4=centre h s := by change (E-(E-4*centre h s))/4=centre h s;ring
  have q : y+2*x = η*δ (P h) := by dsimp only [y,originY,η,x];ring
  have t : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have t4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have dq : η*δ y+2*(y+2*x) = η*δ (η*δ (P h)) := by
    rw [q]
    change η*δ (η*δ (P h)-2*(P h+2)) + _ = _
    rw [map_sub,Derivation.leibniz _ (2:K),map_add,t,smul_eq_mul,smul_eq_mul]
    ring
  have dH : η*δ H=(2-centre h s)*E-4*(η*δ (centre h s)) := by
    change η*δ (E-4*centre h s)=_
    have de : η*δ E=(2-centre h s)*E := a.dE
    rw [map_sub,Derivation.leibniz _ (4:K),t4,smul_eq_mul,smul_eq_mul]
    linear_combination de
  have dx : η*δ x=2*x+y := by
    change η*δ (P h+2)=_
    rw [map_add,t,add_zero,←q,add_comm]
  refine OriginAG.extract co g mx me md my a.redX a.redE a.redH a.redY dx
    ?_ (M:=η*δ (centre h s)) ?_ a.nzA ?_ ?_ ?_ wx we wd wy wm wa
  · rw [nH];exact a.dE
  · rw [nH];exact dH
  · rw [px,nH];exact a.redM
  · change Tiny134 O A (eqQ2g (x-2) ((E-H)/4) E (y+2*x) (η*δ y+2*(y+2*x)))
    rw [px,nH,dq,q]
    exact a.redQ
  · rw [px,nH,q];exact a.redB

theorem localConstraints (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n=0) : Limits h O s := by
  have a := chart r rows st g hw hu face dq data pole hp hq hn
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have f := deriveFourth co g mz a
  exact ⟨a,project co a,f,escapeOf co f⟩

end QSR.Integration.Ord.AxisField.Lower.OriginAG
