import AffineAB
import ShapeAB
import RadialAB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace SmallAB
open FaceZ



noncomputable def slope (m : Mark Ω B Ψ) (r : Remaining) : ℂ := u2 m r/2

def Required (m : Mark Ω B Ψ) (r : Remaining) : Prop :=
  labels m.a m.b m.lam r.K₀ (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1)
    (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3) (slope m r)

theorem lead (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : TangentT1 h O) (sm : Reduces O (torque h/k h) 0) :
    Required m r ∧ Reduces O (X h - algebraMap ℂ K (slope m r)*W h) 0 := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have mw : W h ∈ O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have md : δ (X h)∈O := (g.2.2.2 _ (l (first_coords h).2.2.2) 1).1 g.1
  have datum (z : K) (mz : z∈O) : ∃ v, Reduces O z v := ⟨_,Reduces.self (⟨_,mz⟩:O)⟩
  obtain ⟨w,rw⟩ := datum _ mw
  obtain ⟨x,rx⟩ := datum _ g.1
  obtain ⟨d,rd⟩ := datum _ md
  obtain ⟨rad,top⟩ := boxes r rows g co mw st sm
  have val := rad_val r co rw rx rd rad
  have eq := (exprRed r co rx rw).unique top
  have const (z : ℂ) : DiffPair68 (intrinsic h) δ O (algebraMap ℂ _ z) 0 :=
    ⟨_,(intrinsic h).algebraMap_mem z,co.specialize z,by rw [Derivation.map_algebraMap];exact Reduces.zero O⟩
  have reg : ∀ z∈intrinsic h, δ z/z∈O := fun z hz => by
    simpa only [one_mul] using g.2.2.1 z hz
  have tr : Transcendental ℂ w := transN1r co tw base rw
  have dw : DiffPair68 (intrinsic h) δ O w (-algebraMap ℂ _ (cst m)-w^2) := by
    refine ⟨_,l (first_coords h).2.1,rw,?_⟩
    obtain ⟨_,_,qs,_⟩ := prev.2 O base st
    have b := (qs.sub (rw.pow 2)).sub (cp h co)
    rw [add_sub_cancel_right,add_sub_cancel_right] at b
    change Reduces O (δ (W h)) (-constant h co-w^2)
    convert b using 1
    ring
  have dx : DiffPair68 (intrinsic h) δ O x (-3*w*x+algebraMap ℂ _ (u0 m r)+
     algebraMap ℂ _ (u1 m r)*w+algebraMap ℂ _ (u2 m r)*w^2) :=
    ⟨_,l (first_coords h).2.2.2,rx,by rw [val] at rd;exact rd⟩
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb : (m.b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have na0 : co0 m r≠0 := mul_ne_zero (by norm_num : (144:ℂ)≠0) (pow_ne_zero 2 na)
  obtain ⟨i,z,line⟩ := affine co const reg _ (co1 m r) (co2 m r) (co3 m r) (co4 m r) (co5 m r)
     (co6 m r) _ _ _ _ na0 tr dw dx eq
  obtain ⟨ha,hb,hc⟩ := constants co const reg _ _ _ _ _ _ tr dw dx line
  have dom := cubic tr (co0 m r) (co1 m r) (co2 m r) (co3 m r) (co4 m r) (co5 m r)
     (co6 m r) i z line eq
  obtain ⟨hz,go⟩ := shape m.a m.b m.lam r.K₀ (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1)
    (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3) i z na nb ha hb hc dom
  have hs : slope m r=z := by unfold slope;linear_combination -ha/2
  constructor
  · unfold Required
    rw [hs]
    exact go
  rw [hz,map_zero,zero_add] at line
  have q := rx.sub ((co.specialize z).mul rw)
  rw [hs]
  change x=putConstant co z*w at line
  rwa [line,sub_self] at q

end SmallAB
end QSR.Integration.Ord.AxisField.Lower
