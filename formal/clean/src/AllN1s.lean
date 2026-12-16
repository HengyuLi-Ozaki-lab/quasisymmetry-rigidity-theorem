import EndsN1s
import TorqueN1s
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

def WeightsN1s (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  let e := (X h)⁻¹
  e*k h∈O ∧ (e*k h)⁻¹∈O ∧ W h∈O ∧
    (∀ n : ℕ, e^(n+1)*δ^[n] (X h)∈O ∧ e^(n-2)*δ^[n] (inc (torsion h))∈O) ∧
    (∀ i, Reduces O (bendN1q h e/e) i → Reduces O (measuredN1s h r e/e) (-240*i)) ∧
    (CutN1s h r O → GainsN1s h O)

theorem weightsN1s (r : Remaining) (rows : FieldRows h r)
    {R : ResidueField O} (g : MovingW0j h O (X h)⁻¹ R) (ok : X h/k h∈O) :
    WeightsN1s h r O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨mv,eq,d,md,sq⟩ := boundedN1p r rows g ok
  subst R
  let e := (X h)⁻¹
  have nd : d≠0 := by intro a;rw [a] at sq;norm_num at sq
  have ek := as_member ((Reduces.one O).div md nd)
  rw [one_div,inv_div,div_eq_inv_mul] at ek
  obtain ⟨prev,_,ddv⟩ := fixedW0p r rows g ok
  obtain ⟨_,mx,_,_,rel⟩ := prev.1
  refine ⟨ek,?_,g.iw,?_,?_,gainsN1s r rows g ok⟩
  · rw [mul_inv_rev,inv_inv,←div_eq_inv_mul]
    exact ok
  · intro n
    have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    have x := growN1s g (l (first_coords h).2.2.2) (t:=e)
      (by unfold e;rw [g.one];exact O.one_mem) n
    rw [pow_succ']
    exact ⟨x,torsionJetsN1s g ok mv prev.2.2.1 ddv n⟩
  · intro i rb
    obtain ⟨j,rj⟩ : ∃ j, Reduces O (corrN1q h e/e) j := ⟨_,Reduces.self (⟨_,mx⟩:O)⟩
    exact readN1s r g rb rj (rel _ _ rb rj)
def Weight0N1s (h : Ready u m) (r : Remaining) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → X h∉O → W h∈O → WeightsN1s h r O

def Weight1N1s (h : Ready u m) (r : Remaining) : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 →
    X h∉O → WeightsN1s h r O

theorem weight0N1s (r : Remaining) (rows : FieldRows h r) (prev : EndsW0j h) : Weight0N1s h r := by
  intro O co out bad mw
  obtain ⟨_,R,g,t⟩ := (prev O co out).resolve_left (fun p => bad p.1)
  exact weightsN1s r rows (R:=R) ⟨g,mw⟩ (t.resolve_right (fun q => q.1 mw)).2.1

theorem weight1N1s (r : Remaining) (rows : FieldRows h r)
    (cur : CurvatureTwo h) (prev : EndsW1o h) : Weight1N1s h r := by
  intro O base st bad
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  have mw : W h∈O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
  have sm := (prev.2 O base st).1
  obtain ⟨b,eq,_,sz⟩ := pole_inverse bad
  have ti : Reduces O (X h)⁻¹ 0 := ⟨b,eq_inv_of_mul_eq_one_left eq,sz⟩
  have su := sm.mul ti
  rw [←div_eq_mul_inv,zero_mul] at su
  obtain ⟨R,g⟩ := movingW1i h cur.2.2 base st bad su
  have f : ClockW0j h O (X h)⁻¹ R :=
    ⟨co,st,g.te,g.ne,g.me,g.one,g.log,g.still,g.de,g.pos,g.strict⟩
  exact weightsN1s r rows (R:=R) ⟨f,mw⟩ (prev.1 O base st).2.1



end QSR.Integration.Ord.AxisField.Lower
