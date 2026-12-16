import Rows2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 65000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {w v t p c q e Q : ResidueField O}

theorem replace2g {N z : K} {x y : ResidueField O}
    (g : Tangent69 h O η) (pair : Pair74 h O η N x y) (mz : z ∈ intrinsic h)
    (red : Reduces O (N*z) x) : Reduces O (N*η*δ z) y := by
  obtain ⟨w,mw,r,s⟩ := pair
  have d := red.sub r
  rw [← mul_sub,sub_self] at d
  have t := Rate73.small g (sub_mem mz mw) d
  rw [map_sub,mul_sub] at t
  simpa only [sub_add_cancel,zero_add] using t.add s

structure Jet2g (h : Ready u m) (O : ValuationSubring K) (η : K)
    (s : ℂ) (p f j : ResidueField O) : Prop where
  zmem : z2g h s ∈ intrinsic h
  x0 : Reduces O (η*X h) 1
  u0 : Reduces O (η*x2g h) 1
  u1 : Reduces O (η^2*δ (x2g h)) p
  u2 : Reduces O (η^3*δ (δ (x2g h))) f
  u3 : Reduces O (η^4*δ (δ (δ (x2g h)))) j
  z0 : Reduces O (η*z2g h s) 0
  z1 : Reduces O (η^2*δ (z2g h s)) 0
  z2 : Reduces O (η^3*δ (δ (z2g h s))) 0
  z3 : Reduces O (η^4*δ (δ (δ (z2g h s)))) 0

theorem jet2g (g : Tangent69 h O (X h)⁻¹) (st : Reduces O (k h)⁻¹ 0)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (f : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (s : ℂ) (sg : putConstant co s = -2*(t*v)) :
    Jet2g h O (X h)⁻¹ s p (q+2*p^2) (Q+7*p*q+6*p^3) := by
  let η := (X h)⁻¹
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := lo (first_coords h).2.2.2
  have mw := lo (first_coords h).2.1
  have mu : x2g h ∈ intrinsic h := sub_mem mx mw
  have mz : z2g h s ∈ intrinsic h := sub_mem
    (mul_mem (pow_mem (intrinsic_jets h 0).1 2) (mem74 h).1)
    (mul_mem ((intrinsic h).algebraMap_mem _) mu)
  have nx : X h ≠ 0 := fun hz => g.ne (by rw [hz,inv_zero])
  have hx : Reduces O (η*X h) 1 := by rw [show η*X h=1 from inv_mul_cancel₀ nx];exact Reduces.one O
  have h0 : Reduces O (η*x2g h) 1 := by
    simpa only [x2g,mul_sub,zero_mul,sub_zero] using hx.sub (g.tiny.mul hw)
  have xx : Pair74 h O η η 1 p :=
    ⟨_,mx,hx,by rw [← pow_two]; exact f.curvature⟩
  have x1 : Pair74 h O η (η^2) p (q+2*p^2) := by
    convert f.dp.times (xx.mul xx) using 1 <;> ring
  have x2 : Pair74 h O η (η^3) (q+2*p^2) (Q+7*p*q+6*p^3) := by
    have d := (dq.add ((f.dp.times f.dp).num 2)).times ((xx.mul xx).mul xx)
    simp only [Nat.cast_ofNat] at d
    convert d using 1 <;> ring
  have h1 := replace2g g xx mu h0
  rw [← pow_two] at h1
  have h2 := replace2g g x1 (intrinsic_stable h _ mu) h1
  rw [← pow_succ] at h2
  have h3 := replace2g g x2 (intrinsic_stable h _ (intrinsic_stable h _ mu)) h2
  rw [← pow_succ] at h3
  obtain ⟨_,_,hs,_⟩ := jets77 h co st g hw hu (Reduces.self (⟨_,g.du⟩ : O))
  have z0 : Reduces O (η*z2g h s) 0 := by
    have o := (f.speed.mul hs).sub ((co.specialize s).mul h0)
    rw [sg] at o
    convert o using 1
    · unfold z2g y2g η
      ring
    · ring
  have z1 := Rate73.small g mz z0
  rw [← pow_two] at z1
  have z2 := Rate73.small g (intrinsic_stable h _ mz) z1
  rw [← pow_succ] at z2
  have z3 := Rate73.small g (intrinsic_stable h _ (intrinsic_stable h _ mz)) z2
  rw [← pow_succ] at z3
  exact ⟨mz,hx,h0,h1,h2,h3,z0,z1,z2,z3⟩

end QSR.Integration.Ord.AxisField.Lower
