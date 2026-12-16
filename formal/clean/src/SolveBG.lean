import PullBG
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
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R : K}
variable {σ : ℕ → K}
theorem dm10 (q : MotionBG h O η σ) (g : Tangent69 h O η)
    (p : Tiny134 O R (gap10M.eval σ)) :
    Tiny134 O R (gap10D.eval σ) := by
  have ok : goodBG tenmSol=true := by decide +kernel
  rw [gap10M,subHW1j_eval,atom_evalHW1j] at p
  have d := p.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (sub_mem q.base.old.ih (wideMem q.inside ok))
  rw [map_sub,mul_sub,q.base.old.dh,diff_specBG q.drive _ ok] at d
  rw [gap10D,subHW1j_eval,atom_evalHW1j]
  exact d

theorem dy10 (q : MotionBG h O η σ) (g : Tangent69 h O η)
    (p : Tiny134 O R (gap10Y.eval σ)) :
    Tiny134 O R (139968*σ 15-(D6 tenySol).eval σ) := by
  have ok : goodBG tenySol=true := by decide +kernel
  rw [gap10Y,subHW1j_eval,mul_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at p
  have d := p.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (sub_mem (mul_mem (ofNat_mem (intrinsic h) 139968) (q.base.old.inside 11 (by decide))) (wideMem q.inside ok))
  have n : δ (139968:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (139968:ℂ)
  rw [map_sub,mul_sub,diff_specBG q.drive _ ok,Derivation.leibniz,smul_eq_mul,smul_eq_mul,n,
    mul_zero,add_zero,mul_left_comm η (139968:K),q.base.old.drive 11 (by decide),velocitySlot11] at d
  exact d



structure Pivot10 (O : ValuationSubring K) (ρ : K) (σ : ℕ → K) : Prop where
  cm : Tiny134 O ((ρ^2)^5) (gap10M.eval σ)
  cy : Tiny134 O ((ρ^2)^5) (gap10Y.eval σ)
  cq : Tiny134 O ((ρ^2)^5) (gap10Q.eval σ)

theorem SourceBG.solve (a : SourceBG h O η ρ σ) : Pivot10 O ρ σ := by
  let c := a.stage
  letI : CharZero (ResidueField O) := c.co.characteristic
  have p := a.pullP
  rw [sum10P,mul_evalHW1j] at p
  have cm := p.cancel (pivot10MP c) (by norm_num)
  have cd := dm10 a.motion a.tangent cm
  have cq := triangular8 (a:=tenHD) (b:=gap10D) (f:=tenHM) (d:=gap10M)
    (j:=tenHQ) (k:=gap10Q) a.pullH (member131 c.mem tenHD) cd
      (member131 c.mem tenHM) cm (pivot10HQ c) (by norm_num)
  have cy := triangular8last (a:=tenGD) (b:=gap10D) (f:=tenGM) (d:=gap10M)
    (j:=tenGQ) (k:=gap10Q) (l:=tenGY) (m:=gap10Y) a.pullG (member131 c.mem tenGD) cd
      (member131 c.mem tenGM) cm (member131 c.mem tenGQ) cq (pivot10GY c) (by norm_num)
  exact ⟨cm,cy,cq⟩

theorem SourceBG.check (a : SourceBG h O η ρ σ) {v : CutBB.Tape} (ck : CutBB.clean 10 v=true) :
    Tiny134 O ((ρ^2)^5) (v.exact.eval σ) := by
  rw [←pow_mul]
  exact a.atScale.sound ck

end QSR.Integration.Ord.AxisField.Lower.OriginAS
