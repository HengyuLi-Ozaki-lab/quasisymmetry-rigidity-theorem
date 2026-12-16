import OctRowsBB
import WidthAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {σ : ℕ → K} {s : ℂ} {r : Remaining}

structure Shear8 (σ : ℕ → K) : Prop where
  g₀ : jetGap0.eval σ=0
  g₁ : jetGap1.eval σ=0
  g₂ : jetGap2.eval σ=0

theorem shear8 (a : Physical h s O r σ)
    (g : Tangent69 h O (X h)⁻¹) (nz : z2g h s≠0) (mz : z2g h s∈intrinsic h) :
    Shear8 (liftJet h s σ) := by
  let η := (X h)⁻¹
  let S := algebraMap ℂ K s
  let T := η*k h^2
  let τ := liftJet h s σ
  have l := a.law
  have sid : 2*τ 2*τ 0=S := l.ext.sign
  have tid : τ 14=T := l.ext.temp
  have xid : τ 10=P h+2 := rfl
  have obj : η=4*τ 9*τ 13*(S*T) := by
    have A : S*T*τ 9=originA h s := mul_div_cancel₀ _ (mul_ne_zero l.ns l.nt)
    calc
      _ = originA h s * (z2g h s)⁻¹ := l.az.symm
      _ = _ := by rw [←A];change S*T*τ 9*(z2g h s)⁻¹=4*τ 9*((z2g h s)⁻¹/4)*(S*T);ring
  have drv : ∀ j, j<15 → η*δ (τ j)=(speed j).eval τ := shearMotion a g mz
  have g0 : τ 14*τ 19=sh0.eval τ := by
    have eq : η*τ 19=(speed 1).eval τ := (show η*δ (τ 1) = η*τ 19 from l.ww).symm.trans (drv 1 (by decide))
    apply mul_left_cancel₀ (show η≠0 from g.ne)
    rw [←mul_assoc,mul_comm η,mul_assoc,eq,obj,←tid,←sid]
    simp only [speed,if_true,sh0,mul_evalHW1j,add_evalHW1j,atom_evalHW1j,powHW1j_eval,lit_evalHW1j,
      Int.cast_ofNat,Int.cast_neg,Int.cast_one]
    ring
  obtain ⟨z1,z2,z3⟩ := shearCoeffs a g nz
  have d₁ : D η (τ 19)=τ 20 := by
    rw [show τ 19=_ from z1];exact z2.symm
  have d₂ : D η (τ 20)=τ 21-P h*τ 20 := by
    have de : δ η= -P h := by
      dsimp only [η,P];rw [Derivation.leibniz_inv,smul_eq_mul];ring
    change τ 20=η*δ (δ (W h)) at z2
    change τ 21=η^2*δ (δ (δ (W h))) at z3
    rw [z2,z3,D_mul,D,D,de]
    ring
  have dt : D η (τ 14)=(2-P h)*τ 14 := by rw [tid];exact l.t
  have g1 : τ 14*τ 20=sh1.eval τ := by
    have d : D η (sh0.eval τ)=(D6 sh0).eval τ := diff_specAS drv sh0 (by decide +kernel)
    rw [←g0,D_mul,dt,d₁] at d
    simp only [sh1,subHW1j_eval,mul_evalHW1j,add_evalHW1j,atom_evalHW1j,lit_evalHW1j,
      Int.cast_ofNat,Int.cast_neg,Int.cast_one,←d,←g0,xid];ring
  have g2 : τ 14*τ 21=sh2.eval τ := by
    have d : D η (sh1.eval τ)=(D6 sh1).eval τ := diff_specAS drv sh1 (by decide +kernel)
    rw [←g1,D_mul,dt,d₂] at d
    simp only [sh2,add_evalHW1j,mul_evalHW1j,atom_evalHW1j,lit_evalHW1j,
      Int.cast_ofNat,Int.cast_neg,Int.cast_one,←d,←g1,xid];ring
  change Shear8 τ
  constructor <;> simp only [jetGap0,jetGap1,jetGap2,subHW1j_eval,mul_evalHW1j,atom_evalHW1j,g0,g1,g2,sub_self]

theorem Shear8.zeta (a : Shear8 σ) (p q r : Form65) :
    (Form65.add (.mul p jetGap0) (.add (.mul q jetGap1) (.mul r jetGap2))).eval σ=0 := by
  simp only [mul_evalHW1j,add_evalHW1j,a.g₀,a.g₁,a.g₂,mul_zero,add_zero]

theorem Shear8.zP (a : Shear8 σ) : z8P.eval σ=0 := by
  unfold z8P
  apply a.zeta

theorem Shear8.zH (a : Shear8 σ) : z8H.eval σ=0 := by
  unfold z8H
  apply a.zeta

theorem Shear8.zG (a : Shear8 σ) : z8G.eval σ=0 := by
  unfold z8G
  apply a.zeta

end QSR.Integration.Ord.AxisField.Lower.OriginAS
