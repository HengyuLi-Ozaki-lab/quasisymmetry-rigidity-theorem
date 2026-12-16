import ForceN1r
import ProfileN1r
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}

def QuadraticN1r (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  let e := (X h)⁻¹
  ∀ co : ConstantsIn O, ∃ w v, Reduces O (W h) w ∧
    Reduces O (bendN1q h e/e) (16*v) ∧ Reduces O (corrN1q h e/e) (-2*v) ∧ EquationN1r h r co w v

theorem fixedN1r (r : Remaining) (rows : FieldRows h r)
    {R : ResidueField O} (g : MovingW0j h O (X h)⁻¹ R) (ok : X h/k h∈O) :
    QuadraticN1r h r O := by
  obtain ⟨mv,eq,_⟩ := boundedN1p r rows g ok
  subst R
  letI : CharZero (ResidueField O) := g.co.characteristic
  let e := (X h)⁻¹
  obtain ⟨b,x,z,_,f⟩ := fixedN1q r rows g ok
  obtain ⟨w,hw⟩ : ∃ w, Reduces O (W h) w := ⟨_,Reduces.self (⟨_,g.iw⟩:O)⟩
  obtain ⟨i,ri⟩ : ∃ i, Reduces O (bendN1q h e/e) i := ⟨_,Reduces.self (⟨_,b⟩:O)⟩
  obtain ⟨j,rj⟩ : ∃ j, Reduces O (corrN1q h e/e) j := ⟨_,Reduces.self (⟨_,x⟩:O)⟩
  let v := -j/2
  have rb : Reduces O (bendN1q h e/e) (16*v) := by
    rw [show 16*v=i by rw [f _ _ ri rj];unfold v;ring];exact ri
  have rx : Reduces O (corrN1q h e/e) (-2*v) := by
    rw [show -2*v=j by unfold v;ring];exact rj
  intro co
  exact ⟨w,v,hw,rb,rx,forceN1r r rows g mv hw rb rx z⟩

theorem restrictN1r (r : Remaining) (tw : Transcendental ℂ (W h))
    (base : ∀ z ∈ FW1g h, z∈O) (q : QuadraticN1r h r O)
    (zero : Reduces O (bendN1q h (X h)⁻¹/(X h)⁻¹) 0) : SpecialN1r m r := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨w,v,hw,rb,_,eq⟩ := q co
  have zv := (mul_eq_zero.mp (rb.unique zero)).resolve_left (by norm_num : (16:ResidueField O)≠0)
  subst v
  unfold EquationN1r quadN1r at eq
  simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_zero,zero_add] at eq
  exact profileN1r r co tw base hw eq

end QSR.Integration.Ord.AxisField.Lower
