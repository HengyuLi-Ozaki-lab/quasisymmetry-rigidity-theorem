import Assembly46
import Chart47
import FastCert47

/-! At dimension at least five one prescribed center suffices. The monic
equation and the two reduced rows are explicit remaining obligations. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1800000

section General
variable {F : Type} [Field F] {O : ValuationSubring F} {u v : F}
    (c : FastChart O u v) (t : F)

def FastMonic : Prop :=
  let D := residue O c.e
  let V := residue O c.V
  let z := (c.e:F)^2*t
  ∃ p q : O, z^2+(p:F)*z+(q:F)=0 ∧ residue O p=11*V*D ∧
    residue O q=27*V^2*D^2-100*D^4

def FastRest : Prop :=
  let D := residue O c.e
  let V := residue O c.V
  ∀ w : O, (w:F)=(c.e:F)^2*t →
    let T := residue O w;
    (-28*T*V*D+V^4-92*V^2*D^2+2560*D^4=0) ∧
    12*T*V^3+796*T*V*D^2+73*V^4*D+5380*V^2*D^3+16960*D^5=0

theorem fast_impossible [CharZero (ResidueField O)] (zero : residue O c.U = 0)
    (main : FastMonic c t) (rest : FastRest c t) : False := by
  obtain ⟨p,q,eq,rp,rq⟩ := main
  let w : O := ⟨(c.e:F)^2*t,quadratic_mem (a:=p) (b:=q) eq⟩
  have e : w^2+p*w+q=0 := Subtype.ext eq
  have a := congrArg (residue O) e
  rw [map_add,map_add,map_pow,map_mul,map_zero,rp,rq] at a
  refine no_limit (t:=residue O w) (c.alternatives zero) ⟨?_,rest w rfl⟩
  linear_combination a

end General

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def FastCoefficients : Prop :=
  ∀ (O : ValuationSubring K), FastCenter h f O → ∀ c : FastChart O (fastU h) (fastV h),
    residue O c.U = 0 → FastMonic c (fastT h) ∧ FastRest c (fastT h)

theorem fast_failure (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 5 ≤ Algebra.trdeg ℂ (intrinsic h)) :
    ∃ O : ValuationSubring K, FastCenter h f O ∧
      ∃ c : FastChart O (fastU h) (fastV h), residue O c.U = 0 ∧
        (residue O c.e = 1 ∨ residue O c.e = 0 ∧ residue O c.V = 1) ∧
        ¬ (FastMonic c (fastT h) ∧ FastRest c (fastT h)) := by
  obtain ⟨O,p⟩ := measured_center h r f rows mf high
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨c⟩ := choose_fast_chart O (fastU h) (fastV h)
  have zero := measured_fast_zero h r f mf p c
  exact ⟨O,p,c,zero,c.alternatives zero,
    fun both => fast_impossible c _ zero both.1 both.2⟩

theorem pair_of_fast (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (tests : FastCoefficients h f) :
    f.AlgebraicPair ∧ Algebra.trdeg ℂ (intrinsic h) ≤ 4 ∧ intrinsic h = L h 2 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have pair : f.AlgebraicPair := by
    by_contra bad
    obtain ⟨O,p,c,zero,_,failure⟩ :=
      fast_failure h r f rows mf (five_of_not_pair h r f rows mf bad)
    exact failure (tests O p c zero)
  exact ⟨pair,(pair_iff_four h r f rows mf).mp pair,
    stabilizes _ _ _ (f.acceleration_iff.mp pair)⟩

end QSR.Integration.Ord.AxisField
