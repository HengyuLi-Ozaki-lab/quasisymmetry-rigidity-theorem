import Bound94
import Disc94
import Force94
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Size94 (O : ValuationSubring K) (η : K) :=
  disc94 h r ∈ intrinsic h ∧ disc94 h r ≠ 0 ∧
  Reduces O ((k h)⁻¹^4 * disc94 h r) 0 ∧ η / ((k h)⁻¹^4 * disc94 h r) ∈ O

theorem size94 (rows : FieldRows h r) {w v : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η / (k h)⁻¹^2) 0)
    (vert : Vertical71 h O η) (fast : Fast80 h O co η v 4) :
    Size94 h r O η := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨b,d,f,z,q,t,l,_,hb,hd,_,_,hs,_,_,_,_,_,_,_,_,_,_,_,_,_,db,mode⟩ := fast
  rcases mode with ⟨b3,_⟩ | ⟨_,nb,null,_⟩ | ⟨b5,_⟩ | ⟨b6,_⟩
  · exact False.elim ((by decide : (4 : Fin 7) ≠ 3) b3)
  · have nd : d ≠ 0 := fun z => nb (db.mp z)
    have na : putConstant co (m.a:ℂ) ≠ 0 :=
      (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    obtain ⟨hd₀,small⟩ := disc_small94 h r co st hw hb nb hs null
    have fr := force94 h r rows co st g hw hu nx hb nb sm vert.1 hd
    have nz : -(4*putConstant co (m.a:ℂ)^2*(d/b)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ na)) (div_ne_zero nd nb))
    obtain ⟨ne,bd⟩ := bound94 h g hd₀ vert.1 hw nz fr
    exact ⟨hd₀,ne,small,bd⟩
  · exact False.elim ((by decide : (4 : Fin 7) ≠ 5) b5)
  · exact False.elim ((by decide : (4 : Fin 7) ≠ 6) b6)

theorem measured_size94 (rows : FieldRows h r) (sel : Selected80 h 4) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 4 ∧ Size94 h r O η := by
  rcases sel with ⟨e,_⟩|⟨e,_⟩|⟨_,O,co,w,v,η,st,hw,hu,_,ind,g,_,fast,_,_,nx,_,_,_,_,rest⟩
  · exact False.elim ((by decide : (4 : Fin 7) ≠ 0) e)
  · exact False.elim ((by decide : (4 : Fin 7) ≠ 1) e)
  rcases rest with ⟨e,_⟩|⟨sm,mode⟩
  · exact False.elim ((by decide : (4 : Fin 7) ≠ 2) e)
  have vert := (fast sm).1
  exact ⟨O,co,w,v,η,st,hw,hu,ind,g,vert,nx,sm,mode,
    size94 h r rows co st g hw hu nx sm vert mode⟩

end QSR.Integration.Ord.AxisField.Lower
