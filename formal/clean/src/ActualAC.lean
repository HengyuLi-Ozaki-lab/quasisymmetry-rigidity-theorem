import ReductionAC
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAC
open FaceZ




open SmallAB

theorem prepare (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : TangentT1 h O) (sm : Reduces O (torque h/k h) 0) (mt : torque h∉O)
    (co : ConstantsIn O) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    let C := constant h co
    let H := putConstant co (slope m r)
    ∃ w y : ResidueField O, Transcendental ℂ w ∧
      Reduces O (W h) w ∧ Reduces O (δ (W h)) (-C-w^2) ∧ Reduces O (X h) (H*w) ∧
      Reduces O (speed h) y ∧ Reduces O (δ (speed h)) (gradY C H w y) ∧ 3*H-2=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let C := constant h co
  let H := putConstant co (slope m r)
  have mw : W h ∈ O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have my : speed h ∈ O := by
    have u := g.2.2.1 _ (torsion_mem h)
    rw [one_mul] at u
    exact u
  have mY : speed h∈intrinsic h := div_mem (intrinsic_stable h _ (torsion_mem h)) (torsion_mem h)
  have mf : δ (speed h)∈O := (g.2.2.2 _ mY 1).1 my
  have datum (z : K) (mz : z∈O) : ∃ v, Reduces O z v := ⟨_,Reduces.self (⟨_,mz⟩:O)⟩
  obtain ⟨w,rw⟩ := datum _ mw
  obtain ⟨y,ry⟩ := datum _ my
  obtain ⟨f,rf⟩ := datum _ mf
  have tr : Transcendental ℂ w := transN1r co tw base rw
  have nw : w≠0 := by intro eq;rw [eq] at tr;exact tr isAlgebraic_zero
  have dw : Reduces O (δ (W h)) (-C-w^2) := by
    obtain ⟨_,_,qs,_⟩ := prev.2 O base st
    have b := (qs.sub (rw.pow 2)).sub (cp h co)
    rw [add_sub_cancel_right,add_sub_cancel_right] at b
    convert b using 1
    unfold C
    ring
  obtain ⟨v,rg⟩ := lead r rows tw prev base st g sm
  have tv := tags r v
  have rh : Reduces O (hub m r) H := tv.val.symm ▸ co.specialize (slope m r)
  have rg' : Reduces O (gap h r) 0 := by rwa [gap,tv.val]
  have rx : Reduces O (X h) (H*w) := by
    have x := rg.add ((co.specialize (slope m r)).mul rw)
    rwa [sub_add_cancel,zero_add] at x
  have rd : Reduces O (δ (X h)) (H*(-C-w^2)) := by
    have md := sub_mem (l (first_coords h).2.2.2)
      (mul_mem ((intrinsic h).algebraMap_mem (slope m r)) (l (first_coords h).2.1))
    have a := (g.2.2.2 _ md 1).2 rg
    change Reduces O (δ (X h-algebraMap ℂ K (slope m r)*W h)) 0 at a
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_algebraMap,
      mul_zero,add_zero] at a
    have d := a.add ((co.specialize (slope m r)).mul dw)
    rwa [sub_add_cancel,zero_add] at d
  have nt : torque h≠0 := by intro eq;rw [eq] at mt;exact mt O.zero_mem
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have tm : Reduces O (torque h)⁻¹ 0 := by
    obtain ⟨e,eq,_,v⟩ := pole_inverse mt
    exact ⟨e,eq_inv_of_mul_eq_one_left eq,v⟩
  have sk : torque h/k h*(torque h)⁻¹*k h=1 := by field_simp; ring
  have tz : (torque h)⁻¹*torque h=1 := inv_mul_cancel₀ nt
  have bx := physical r g co mw sm tm sk (q:=0) (by rw [pow_zero,one_mul,tz])
  have ef : f=gradY C H w y := by
    have t := (slowValue r rows bx sk tz rw rx rd ry rf).2
    rw [t]
    change _=gradY (constant h bx.co) H w y
    unfold gradY C
    ring
  rw [ef] at rf
  refine ⟨w,y,tr,rw,dw,rx,ry,rf,?_⟩
  have reg : ∀ z∈intrinsic h, δ z/z∈O := fun z hz => by
    simpa only [one_mul] using g.2.2.1 z hz
  have const (z : ℂ) : DiffPair68 (intrinsic h) δ O (algebraMap ℂ _ z) 0 :=
    ⟨_,(intrinsic h).algebraMap_mem z,co.specialize z,by rw [Derivation.map_algebraMap];exact Reduces.zero O⟩
  have hw : DiffPair68 (intrinsic h) δ O w (-C-w^2) := ⟨_,l (first_coords h).2.1,rw,dw⟩
  have hy : DiffPair68 (intrinsic h) δ O y (gradY C H w y) := ⟨_,mY,ry,rf⟩
  obtain ⟨z,hz,eq⟩ := transfer r rows tv nt st sm tm bx nw (cp h co) rh rw rg' rx rd ry rf
  have p := necessity reg (const (cst m)) (const (slope m r)) hw hy hz eq
  rcases mul_eq_zero.mp p with t|a
  · exact t
  have b := normalLinear reg (const (cst m)) (const (slope m r)) hw hy a
  have nc : cst m≠0 := by
    unfold cst
    rw [←Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr m.laws.elliptic.ne'
  exact (inconsistent tr nc a b).elim

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
