import Check63_2
import Low63
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

include p in
theorem scale_seven (kn : KnownSeven h c) :
    Sized63 O ((δ (k h))⁻¹) c.e 1 (symbol55 h r) 6 10 := by
  have six : KnownSix h c := fun n hn le => kn n hn (by omega)
  have old := final_sized h r p c six (n:=10) (by decide)
  intro i hi le
  by_cases t : i=34 ∨ i=35
  · simp only [show ((1:O):K) = (1:K) from rfl,one_pow,mul_one]
    rcases t with a|a
    · subst i
      exact (kn 7 (by decide) (by decide)).1
    · subst i
      exact (kn 7 (by decide) (by decide)).2
  have eq : order63 6 i = order56 6 i := if_neg t
  rw [eq] at le
  unfold extra63 level63
  rw [eq]
  exact old i hi le

include p in
theorem ddb_head (rows : FieldRows h r) (kn : KnownSeven h c) :
    Reduces O (((δ (k h))⁻¹)^11*(c.e:K)^6*read55 h r head63_2) 0 := by
  have u : Reduces O (Pack.basis (symbol55 h r)) (1*putConstant p.base (m.a:ℂ)) :=
    p.curv.mul (p.base.specialize (m.a:ℂ))
  have nz : 1*putConstant p.base (m.a:ℂ) ≠ 0 :=
    mul_ne_zero one_ne_zero ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have out := check_smallx p.base p.small (scale_seven h r p c kn) u nz
    (runCode_spec h r (.sub actual63_2 head63_2)) support63_2
  simp only [show ((1:O):K) = (1:K) from rfl,one_pow,mul_one] at out
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using p.base.specialize (3:ℂ)
  have ha : Reduces O (realInclusion m.a) _ := p.base.specialize (m.a:ℂ)
  have q := (three.mul (ha.pow 2)).mul (p.curv.pow 11)
  have zero := (hidden_seven h r p c rows kn).diff.diff.residue_zero p.small
  exact remove60 q zero out

end QSR.Integration.Ord.AxisField.Fast
