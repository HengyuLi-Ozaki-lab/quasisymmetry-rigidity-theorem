import LabelsAC
import Actual1A
import Apply1B
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

variable {r : Remaining}
abbrev Good (h : Ready u m) (O : ValuationSubring K) (r : Remaining) :=
  SmallAB.Box O (k h)⁻¹ 1 0 (symbolW0q h r)

noncomputable def readable : Term55 → Bool :=
  @Term55.rec (fun _ => Bool)
    (fun n => decide (n<62 ∧ FaceZ.weight 0 n=0)) (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ a => a) (fun _ _ => false) (fun _ _ => false)
    (fun _ _ a b => a && b) (fun _ _ _ _ => false) (fun _ _ a => a)

theorem mem (g : Good h O r) (v : Term55) (m : readable v=true) :
    readW0q h r v ∈ O := by
  induction v with
  | atom i =>
    change decide (i<62 ∧ FaceZ.weight 0 i=0) = true at m
    obtain ⟨l,e⟩ := of_decide_eq_true m
    have r0 := g.bounds i l
    rw [e,pow_zero,one_pow,one_mul,one_mul] at r0
    exact r0
  | lit n => exact natCast_mem O.toSubring n
  | neg _ a => exact O.neg_mem _ (a m)
  | add _ _ a b =>
    obtain ⟨j,l⟩ := Bool.and_eq_true_iff.mp m
    exact O.toSubring.add_mem (a j) (b l)
  | sub _ _ a b =>
    obtain ⟨j,l⟩ := Bool.and_eq_true_iff.mp m
    exact O.toSubring.sub_mem (a j) (b l)
  | mul _ _ a b =>
    obtain ⟨j,l⟩ := Bool.and_eq_true_iff.mp m
    exact O.toSubring.mul_mem (a j) (b l)
  | pow _ n a => exact O.pow_mem (a m) n
  | der => exact absurd m Bool.false_ne_true
  | inv => exact absurd m Bool.false_ne_true
  | div => exact absurd m Bool.false_ne_true

def Small (h : Ready u m) (O : ValuationSubring K) (r : Remaining) (v : Term55) :=
  Reduces O (readW0q h r v) 0

theorem Small.minus {p q : Term55} (a : Small h O r (.add p q)) (b : Small h O r q) :
    Small h O r p := by
  unfold Small at a b ⊢
  change Reduces O (readW0q h r p + readW0q h r q) 0 at a
  simpa only [add_sub_cancel_right,sub_zero] using a.sub b

theorem Small.more {p q : Term55} (a : Small h O r p) (b : Small h O r q) :
    Small h O r (.add p q) := by
  unfold Small at a b
  exact show Reduces O (readW0q h r p + readW0q h r q) 0 by
    simpa only [zero_add] using a.add b

theorem Small.mult {p : Term55} (a : Small h O r p) (g : Good h O r) (q : Term55)
    (chk : readable q=true) : Small h O r (.mul p q) := by
  exact smulW1f a (mem g q chk)

theorem pullHead (p : Term55) (g : Good h O r) {E : PackT.Data}
    (u : PackT.Correct (symbolW0q h r) 0 E)
    (j : SmallAB.test 0 0 80 ((runCode p).plus E.neg)=true) :
    Small h O r p := by
  have e := (runCode_spec h r p).plus u.neg
  rw [neg_zero,add_zero] at e
  have f := g.transfer e j
  rw [pow_zero,one_pow,one_mul,one_mul] at f
  exact f

theorem pullHeadH (p : Term55) (g : Good h O r) {E : PackT.Data}
    (u : PackT.Correct (symbolW0q h r) 0 E)
    (j : SmallAB.test 0 2 80 ((runCode (.mul (.pow (.atom 0) 2) p)).plus E.neg)=true) :
    Small h O r p := by
  have e := (runCode_spec h r (.mul (.pow (.atom 0) 2) p)).plus u.neg
  rw [neg_zero,add_zero] at e
  have f := g.transfer e j
  change Reduces O ((k h)⁻¹^2*1^80*((k h)^2*readW0q h r p)) 0 at f
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  rw [one_pow,mul_one,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at f
  exact f

end QSR.Integration.Ord.AxisField.Lower.Bounded1
