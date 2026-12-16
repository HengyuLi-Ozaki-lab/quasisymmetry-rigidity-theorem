import Bridge81
import Carry81
import Rotate81
import Next81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

theorem no_mode_six81 {w v : ResidueField O} (rows : FieldRows h r)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η / (k h)⁻¹^2) 0)
    (fast : Fast80 h O co η v 6)
    (cert : check81 10 4 (runCode rem81) = true) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨b,d,f,z,q,t,l,_,hb,hd,hf,hz,hs,_,hp,hq,ht,_,_,_,_,_,_,_,_,_,_,mode⟩ := fast
  rcases mode with ⟨b3,_⟩ | ⟨b4,_⟩ | ⟨b5,_⟩ | ⟨_,nb,nn,_,orth,acc,_,eq,ez,et⟩
  · exact (by decide : (6 : Fin 7) ≠ 3) b3
  · exact (by decide : (6 : Fin 7) ≠ 4) b4
  · exact (by decide : (6 : Fin 7) ≠ 5) b5
  subst q z t
  obtain ⟨hk5,hw5⟩ := fifth81 h g nx hd hf hz hp hq ht
  obtain ⟨ix,id,if',iz,iM,ip,iq,it,iN⟩ := norm81 h co nx nb hb hd hf hz hk5 hp hq ht hw5
  have red (c : ℝ) : Reduces O (realInclusion c) (putConstant co (c:ℂ)) :=
    co.specialize (c:ℂ)
  have lift := carry81 (red m.a) (red m.b) hw (red m.lam) (red (r.p₂ 1)) (red (r.p₂ 2))
    ix hs id ip if' iq iz it iM iN
  have zero := top_zero81 h r rows co st g hw hu nx hb nb sm cert
  rw [read_top81] at zero
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact rotate81 na (div_ne_zero (mul_ne_zero two_ne_zero na) nb)
    (by norm_num : (-2 : ResidueField O) ≠ 0) nn orth acc (lift.unique zero)

theorem no_selected_six81 (rows : FieldRows h r)
    (cert : check81 10 4 (runCode rem81) = true) : ¬ Selected80 h 6 := by
  rintro (⟨e,_⟩|⟨e,_⟩|⟨_,O,co,w,v,η,st,hw,hu,_,_,g,_,_,_,_,nx,_,_,_,_,rest⟩)
  · exact (by decide : (6 : Fin 7) ≠ 0) e
  · exact (by decide : (6 : Fin 7) ≠ 1) e
  rcases rest with ⟨e,_⟩|⟨sm,fast⟩
  · exact (by decide : (6 : Fin 7) ≠ 2) e
  exact no_mode_six81 h r rows co st g hw hu nx sm fast cert

end QSR.Integration.Ord.AxisField.Lower
