import Gate1F
import Flow1F
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

variable {r : Remaining} {T : ℂ} {w : ResidueField O}

structure Setup (h : Ready u m) (O : ValuationSubring K) (r : Remaining) (T : ℂ)
    (w : ResidueField O) : Prop where
  co : ConstantsIn O
  rows : FieldRows h r
  test : Profile m r T
  hot : Hot h O r
  good : Good h O r
  tang : TangentT1 h O
  sk : Reduces O (k h)⁻¹ 0
  rw : Reduces O (W h) w
  rx : Reduces O (X h) w
  rt : Reduces O (torque h) (putConstant co T)
  rf : Reduces O (δ (torque h)) 0
  dw : Reduces O (δ (W h)) (-(w^2+putConstant co (cst m)))
  ry : Reduces O (correction h) (-(putConstant co T)^2*w)
  tr : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       Transcendental ℂ w

theorem waves (r : Remaining) (co : ConstantsIn O) (T : ℂ)
    (g : TangentT1 h O) (cold : Cold h O r) (st : Reduces O (k h)⁻¹ 0)
    (rw : Reduces O (W h) w) (rx : Reduces O (X h) w) (rt : Reduces O (torque h) (putConstant co T))
    (dw : Reduces O (δ (W h)) (-(w^2+FaceZ.constant h co)))
    (v : Reduces O (correction h+(algebraMap ℂ K T)^2*W h) 0) :
    Hot h O r ∧ Reduces O (correction h) (-(putConstant co T)^2*w) := by
  obtain ⟨r0,r1,r2,r3⟩ := evolved co T g rw rx rt dw st v
  refine ⟨⟨cold,?_,?_,?_,?_⟩,r0⟩
  · change Reduces O (k h^2*readW0q h r tag6-readW0q h r var0) 0
    rw [readtag6]
    simpa only [sub_self] using r0.sub (liftvar0 r rt rw)
  · change Reduces O (k h^2*readW0q h r tag7-readW0q h r var1) 0
    rw [readtag7]
    simpa only [sub_self] using r1.sub (liftvar1 r co rt rw)
  · change Reduces O (k h^2*readW0q h r tag8-readW0q h r var2) 0
    rw [readtag8]
    simpa only [sub_self] using r2.sub (liftvar2 r co rt rw)
  · change Reduces O (k h^2*readW0q h r tag9-readW0q h r var3) 0
    rw [readtag9]
    simpa only [sub_self] using r3.sub (liftvar3 r co rt rw)

theorem setup (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (prev : EndsW1o h) (base : ∀ z∈FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : TangentT1 h O) (v : Matched h O r T) : ∃ w, Setup h O r T w := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have mw : W h ∈ O := base _ (IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1)))
  let w := residue O ⟨_,mw⟩
  have rw : Reduces O (W h) w := Reduces.self (⟨_,mw⟩:O)
  have tr : Transcendental ℂ w := transN1r co tw base rw
  obtain ⟨p,y,rf,a⟩ := v
  have rt := y.add (co.specialize T)
  rw [sub_add_cancel,zero_add] at rt
  have mt := as_member rt
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have b : Good h O r := SmallAB.physical r g co mw st O.one_mem
    (by rw [mul_one,inv_mul_cancel₀ nk]) (by rw [pow_zero,one_mul,one_mul];exact mt)
  have dw := clock co prev base st rw
  have x := (actualSlope r rows tw prev base st g mt).2.2
  have rx := x.add rw
  rw [sub_add_cancel,zero_add] at rx
  have j := cool r co p g (early r co g rw dw x) rt rf
  obtain ⟨u,c⟩ := waves r co T g j st rw rx rt dw a
  exact ⟨w,co,rows,p,u,b,g,st,rw,rx,rt,rf,dw,c,tr⟩

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
