import WitnessCubicI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

theorem transfer (g : Tangent69 h O (X h)⁻¹)
    (face : FaceW2 h O co v t p c q e)
    (d : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0) (mz : z2g h s∈intrinsic h) :
    let η := (X h)⁻¹
    let Z := z2g h s
    ∃ z, Reduces O Z z ∧ z≠0 ∧ putConstant co s*t = 4*n*z ∧
      Reduces O (η^3*δ (δ (X h))) 8 ∧ Reduces O (η^4*δ (δ (δ (X h)))) (-48) ∧
      Reduces O (η*δ Z) (z*(n+2)) ∧ Reduces O (η^2*δ (δ Z)) (4*n*z) ∧
      Reduces O (η^3*δ (δ (δ Z))) 0 := by
  intro η Z
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨be,me,_⟩ := in_family g d hp hq
  have nb : b≠0 := by rw [be];exact mul_ne_zero (by norm_num) hn
  have iz : Z∈O := Classical.byContradiction (fun bad => nb (pole.mp bad))
  obtain ⟨z,rz⟩ : ∃ z,Reduces O Z z := ⟨_, Reduces.self (⟨_,iz⟩:O)⟩
  have zt : putConstant co s*t = 4*n*z := by
    have e := d.factor.mul rz
    rw [show Z=z2g h s from rfl,mul_assoc,inv_mul_cancel₀ d.nonzero,mul_one,be] at e
    exact ((co.specialize s).mul face.speed).unique e
  have ns : putConstant co s ≠0 := by
    rw [d.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have nz : z≠0 := by
    intro zero
    exact (mul_ne_zero ns face.nt) (zt.trans (by rw [zero,mul_zero]))
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := low (first_coords h).2.2.2
  have mp : P h∈intrinsic h :=
    mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ mx)
  have mn : centre h s∈intrinsic h :=
    add_mem mp (mul_mem (mul_mem (inv_mem mz) g.inside) (intrinsic_stable h _ mz))
  have sy := replace2g g face.dp mp (by rw [one_mul];exact face.curvature)
  rw [one_mul,hq] at sy
  have dn := replace2g g d.dn mn (by rw [one_mul];exact d.rate)
  rw [one_mul,me] at dn
  have sy2 := Rate73.small (t:=1) g
     (mul_mem g.inside (intrinsic_stable h _ mp)) (by rw [one_mul];exact sy)
  rw [one_mul] at sy2
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have p2 := Pair74.cst (h:=h) (η:=η) co 2
  rw [map_ofNat] at p2
  have pn := d.dn
  rw [me] at pn
  have pair := (p2.add (negPair74 pn)).times pn
  rw [← sub_eq_add_neg] at pair
  have dn2 := replace2g g pair (mul_mem g.inside (intrinsic_stable h _ mn))
    (by rw [one_mul];exact dn)
  rw [one_mul] at dn2
  have de : δ η= -P h := by
    dsimp only [η,P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  obtain ⟨f,j,zz,gz,iz'⟩ := Force2aa.coordinates η (X h) Z (P h) (centre h s) d.nonzero rfl rfl de
  have fp := face.curvature
  rw [hp] at fp
  have seven : Reduces O 7 7 := by simpa only [map_ofNat] using co.specialize (7:ℂ)
  have six : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  refine ⟨z,rz,nz,zt,?_,?_,?_,?_,?_⟩
  · rw [f]
    convert sy.add (two.mul (fp.pow 2)) using 1
    norm_num
  · rw [j]
    convert (sy2.add ((seven.mul fp).mul sy)).add (six.mul (fp.pow 3)) using 1
    norm_num
  · rw [zz]
    convert rz.mul (d.rate.sub fp) using 1
    ring
  · rw [gz]
    convert rz.mul ((dn.sub sy).add (d.rate.mul (d.rate.sub fp))) using 1
    ring
  · rw [iz']
    convert rz.mul ((((dn2.sub sy2).add (dn.mul (d.rate.sub fp))).add
      (d.rate.mul (dn.sub sy))).add ((fp.add d.rate).mul
        ((dn.sub sy).add (d.rate.mul (d.rate.sub fp))))) using 1
    ring
end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
