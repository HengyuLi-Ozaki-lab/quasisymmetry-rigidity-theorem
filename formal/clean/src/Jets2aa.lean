import Witness2z
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Force2aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem transfer (g : Tangent69 h O (X h)⁻¹)
    (face : FaceW2 h O co v t p c q e)
    (d : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n=2) (mz : z2g h s∈intrinsic h) :
    let η := (X h)⁻¹
    let Z := z2g h s
    ∃ z, Reduces O Z z ∧ z≠0 ∧ putConstant co s*t = 8*z ∧
      Reduces O (η^3*δ (δ (X h))) 8 ∧
      Reduces O (η*δ Z) (4*z) ∧ Reduces O (η^2*δ (δ Z)) (8*z) := by
  intro η Z
  letI : CharZero (ResidueField O) := co.characteristic
  have b8 : b=8 := by rw [(in_family g d hp hq).1,hn];norm_num
  have iz : Z∈O := Classical.byContradiction (fun bad => by
    have eq := pole.mp bad
    rw [b8] at eq
    norm_num at eq)
  obtain ⟨z,rz⟩ : ∃ z,Reduces O Z z := ⟨_, Reduces.self (⟨_,iz⟩:O)⟩
  have zt : putConstant co s*t = 8*z := by
    have e := d.factor.mul rz
    rw [show Z=z2g h s from rfl,mul_assoc,inv_mul_cancel₀ d.nonzero,mul_one,b8] at e
    exact ((co.specialize s).mul face.speed).unique e
  have ns : putConstant co s ≠0 := by
    rw [d.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have nz : z≠0 := by
    intro zero
    exact (mul_ne_zero ns face.nt) (zt.trans (by rw [zero,mul_zero]))
  obtain ⟨l,u,j,i,_,_,ru,rj,_,_,du,_⟩ := rates2g g face.curvature mz d.nonzero d.regular
  have eq := (face.curvature.add ru).unique d.rate
  have u4 : u=4 := by rw [hp,hn] at eq;linear_combination eq
  have j8 : j=8 := by
    have four := Pair74.cst (h:=h) (η:=η) co 4
    rw [map_ofNat] at four
    have cst := (du.add (negPair74 four)).zero g (by rw [u4];ring)
    rw [u4,hp] at cst
    linear_combination cst
  have x : Reduces O (η^3*δ (δ (X h))) 8 := by
    have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    have mx := lo (first_coords h).2.2.2
    have hx : Reduces O (η*X h) 1 := by
      rw [show η*X h=1 from inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))]
      exact Reduces.one O
    have xx : Pair74 h O η η 1 p :=
      ⟨_,mx,hx,by rw [← pow_two]; exact face.curvature⟩
    have x1 : Pair74 h O η (η^2) p (q+2*p^2) := by
      convert face.dp.times (xx.mul xx) using 1 <;> ring
    have h2 := replace2g g x1 (intrinsic_stable h _ mx) face.curvature
    rw [← pow_succ,hp,hq] at h2
    convert h2 using 1
    norm_num
  refine ⟨z,rz,nz,zt,x,?_,?_⟩
  · have e := rz.mul ru
    rw [show Z=z2g h s from rfl,←mul_assoc,←mul_assoc,mul_inv_cancel₀ d.nonzero,
      one_mul,u4,mul_comm z] at e
    exact e
  · have e := rz.mul rj
    rw [show Z=z2g h s from rfl,←mul_assoc,←mul_assoc,mul_inv_cancel₀ d.nonzero,
      one_mul,j8,mul_comm z] at e
    exact e

end QSR.Integration.Ord.AxisField.Lower.Force2aa
