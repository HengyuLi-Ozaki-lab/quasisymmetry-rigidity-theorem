import Point64
/-! A concrete obstruction at the original finite point. Transferring
the thirteen first variations remains to be done. -/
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

def TangentDefect64 : Prop :=
  ∃ (Q : ℂ) (s : K) (y : Fin 13 → ResidueField O),
    Q^2=8 ∧ Reduces O (algebraMap ℂ K Q) (residue O c.V) ∧
    Direction64 O (deviation64 h c Q) s y ∧
    ¬ Linear64 (putConstant p.base (m.a:ℂ)) (putConstant p.base (m.b:ℂ))
      (putConstant p.base (m.lam:ℂ)) y

theorem finite_defect64 (rows : FieldRows h r) (e : residue O c.e = 1) :
    TangentDefect64 h p c := by
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨q2,atq⟩ := measured_point64 h r p c rows e
  obtain ⟨Q,hQ,rQ⟩ := root64 p.base q2
  have q0 : residue O c.V ≠ 0 := by
    intro eq
    rw [eq] at q2
    norm_num at q2
  have qn := rQ.nonzero q0
  have zero : ∀ i, Reduces O (deviation64 h c Q i) 0 := by
    intro i
    have mQ := p.base.specialize (point64 Q i)
    rw [map_point64 (putConstant p.base),(p.base.specialize Q).unique rQ] at mQ
    have val := (atq i).sub mQ
    rw [sub_self] at val
    have prod := (p.base.specialize (if i.val % 2 = 1 ∨ i = 12 then Q else 1)).mul val
    rw [mul_zero] at prod
    exact prod
  have nz : deviation64 h c Q 12 ≠ 0 := by
    change algebraMap ℂ K Q * ((δ (k h))⁻¹ - algebraMap ℂ K 0) ≠ 0
    rw [map_zero,sub_zero]
    exact mul_ne_zero qn (inv_ne_zero p.nonzero)
  obtain ⟨s,y,dir⟩ := direction64 nz zero
  refine ⟨Q,s,y,hQ,rQ,dir,?_⟩
  intro mat
  have an : putConstant p.base (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  obtain ⟨i,top⟩ := dir.2.2.2
  exact zero_ne_one ((linear64_zero an mat i).symm.trans top)


end QSR.Integration.Ord.AxisField.Fast
