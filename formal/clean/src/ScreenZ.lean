import RationalZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace FaceZ


def Scales (h : Ready u m) (r : Remaining) (O : ValuationSubring K) : Prop :=
  TangentT1 h O ∧
  ∀ co : ConstantsIn O, ∃ w x y d f : ResidueField O,
    Reduces O (W h) w ∧ Reduces O (X h) x ∧ Reduces O (speed h) y ∧
    Reduces O (δ (X h)) d ∧ Reduces O (δ (speed h)) f ∧
    (torque h∈O ∨ (torque h∉O ∧
      ((torque h/k h∈O ∧ k h/torque h∈O) ∨
       (Reduces O (torque h/k h) 0 ∧ Reduces O (label h r) 0 ∧
          f=(2*x-w)*y+(6*w^2-12*w*x+2*constant h co+2*d+8*x^2)-y^2) ∨
       (Reduces O (k h/torque h) 0 ∧ Reduces O (torque h/k h^2) 0 ∧
          Formula (constant h co) w x y ∧ Free h co ∧ Bound h co w ∧ NotNext h co w))))

theorem scales (r : Remaining) (rows : FieldRows h r)
    (tw : Transcendental ℂ (W h)) (prev : EndsW1o h)
    (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (tng : TangentT1 h O) : Scales h r O := by
  refine ⟨tng,?_⟩
  intro co
  have mw : W h ∈ O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
  have my : speed h ∈ O := by
    have g := tng.2.2.1 _ (torsion_mem h)
    rw [one_mul] at g
    exact g
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mY : speed h∈intrinsic h := div_mem (intrinsic_stable h _ (torsion_mem h)) (torsion_mem h)
  have md : δ (X h)∈O := (tng.2.2.2 _ (l (first_coords h).2.2.2) 1).1 tng.1
  have mf : δ (speed h)∈O := (tng.2.2.2 _ mY 1).1 my
  have datum (z : K) (mz : z∈O) : ∃ v, Reduces O z v := ⟨_,Reduces.self (⟨_,mz⟩:O)⟩
  obtain ⟨w,rw⟩ := datum _ mw
  obtain ⟨x,rx⟩ := datum _ tng.1
  obtain ⟨y,ry⟩ := datum _ my
  obtain ⟨d,rd⟩ := datum _ md
  obtain ⟨f,rf⟩ := datum _ mf
  refine ⟨w,x,y,d,f,rw,rx,ry,rd,rf,?_⟩
  by_cases mt : torque h∈O
  · exact Or.inl mt
  refine Or.inr ⟨mt,?_⟩
  have nt : torque h≠0 := by intro eq;rw [eq] at mt;exact mt O.zero_mem
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have inv {z : K} (out : z∉O) : Reduces O z⁻¹ 0 := by
    obtain ⟨e,eq,_,v⟩ := pole_inverse out
    exact ⟨e,eq_inv_of_mul_eq_one_left eq,v⟩
  by_cases a : torque h/k h∈O
  · by_cases b : k h/torque h∈O
    · exact Or.inl ⟨a,b⟩
    have sm := inv b
    rw [inv_div] at sm
    have tm := inv mt
    have sk : torque h/k h*(torque h)⁻¹*k h=1 := by field_simp; ring
    have tz : (torque h)⁻¹*torque h=1 := inv_mul_cancel₀ nt
    have bx := physical r tng co mw sm tm sk (q:=0) (by rw [pow_zero,one_mul,tz])
    exact Or.inr (Or.inl ⟨sm,slowValue r rows bx sk tz rw rx rd ry rf⟩)
  have sm := inv a
  rw [inv_div] at sm
  obtain ⟨_,tm,qs,_⟩ := prev.2 O base st
  change Reduces O (torque h/k h^2) 0 at tm
  have sk : k h/torque h*(torque h/k h^2)*k h=1 := by field_simp; ring
  have tz : (k h/torque h)^2*(torque h/k h^2)*torque h=1 := by field_simp; ring
  have bx := physical r tng co mw sm tm sk tz
  have eq := solve r rows bx tz tng qs rw rx ry rf
  have b := rational co tng tw base qs nt rw rx ry eq
  exact Or.inr (Or.inr ⟨sm,tm,eq,free co tng tw base nt rw rx ry eq,b,notNext b⟩)


end FaceZ
end QSR.Integration.Ord.AxisField.Lower
