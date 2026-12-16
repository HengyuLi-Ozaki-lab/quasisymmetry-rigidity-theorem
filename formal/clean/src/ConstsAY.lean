import ArgAW
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RealAY
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M ξ : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV ChainAW

variable {W : K} {ω : ResidueField O}

theorem quadratic (co : ConstantsIn O) (ne : η≠0)
    (rw : Reduces O W w) (dw : Reduces O (δ W) ω) (A B C : ℂ) :
    arg O η (algebraMap ℂ K A + algebraMap ℂ K B * W^2 - algebraMap ℂ K C * W)
      (putConstant co A + putConstant co B * w^2 - putConstant co C * w) 0
      ((2*putConstant co B*w-putConstant co C)*ω) := by
  have ra := co.specialize A
  have rb := co.specialize B
  have rc := co.specialize C
  have two : Reduces O 2 2 := by simpa using CubicI.num O 2
  refine ⟨(ra.add (rb.mul (rw.pow 2))).sub (rc.mul rw),?_⟩
  unfold Change
  rw [sub_zero,mul_div_cancel_left₀ _ ne]
  convert (((two.mul rb).mul rw).sub rc).mul dw using 1
  simp only [sq,map_sub,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_algebraMap]
  ring

theorem linear (co : ConstantsIn O) (ne : η≠0)
    (rw : Reduces O W w) (dw : Reduces O (δ W) ω) (A B : ℂ) :
    arg O η (algebraMap ℂ K A + algebraMap ℂ K B * W)
      (putConstant co A + putConstant co B * w) 0 (putConstant co B*ω) := by
  have ra := co.specialize A
  have rb := co.specialize B
  refine ⟨ra.add (rb.mul rw),?_⟩
  unfold Change
  rw [sub_zero,mul_div_cancel_left₀ _ ne]
  convert rb.mul dw using 1
  simp only [map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_algebraMap]
  ring

theorem cd (co : ConstantsIn O) (ne : η≠0) (mw : W∈intrinsic h)
    (rw : Reduces O W w) (dw : Reduces O (δ W) ω) (a b s lam p q r : ℂ) :
    let f := algebraMap ℂ K
    let u := putConstant co
    let C := constC (f a) (f b) (f lam) (f p) (f q) (f r) W
    let D := constD (f a) (f b) (f s) (f lam) (f p) (f q) (f r) W
    let c := constC (u a) (u b) (u lam) (u p) (u q) (u r) w
    let d := constD (u a) (u b) (u s) (u lam) (u p) (u q) (u r) w
    arg O η C c 0 ((2*(u b*u lam-4*u p+2*u b*u r/u a)*w-6*u b*u q)*ω) ∧
    arg O η D d 0 ((6*u s*u q/u a-2*(u lam)^2)*ω) ∧ C∈intrinsic h ∧ D∈intrinsic h := by
  let B := b*lam-4*p+2*b*r/a
  have hc := quadratic co ne rw dw (a*b*(b*lam+2*p-9)-4*b^2*r) B (6*b*q)
  have hd := linear co ne rw dw (2*s*B) (6*s*q/a-2*lam^2)
  have mc := sub_mem (add_mem ((intrinsic h).algebraMap_mem (a*b*(b*lam+2*p-9)-4*b^2*r))
    (mul_mem ((intrinsic h).algebraMap_mem B) (pow_mem mw 2)))
    (mul_mem ((intrinsic h).algebraMap_mem (6*b*q)) mw)
  have md := add_mem ((intrinsic h).algebraMap_mem (2*s*B))
    (mul_mem ((intrinsic h).algebraMap_mem (6*s*q/a-2*lam^2)) mw)
  simp only [B,map_add,map_sub,map_mul,map_pow,map_div₀,map_ofNat] at hc hd mc md
  exact ⟨hc,hd,mc,md⟩

end QSR.Integration.Ord.AxisField.Lower.RealAY
