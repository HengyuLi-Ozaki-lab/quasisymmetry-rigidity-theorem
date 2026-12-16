import StepsBE
import SolveBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

structure Defects (O : ValuationSubring K) (σ : ℕ → K) (T : K) : Prop where
  p : Tiny134 O (σ 9*T) (resP.eval σ)
  h : Tiny134 O (σ 9*T) (resH.eval σ)
  g : Tiny134 O (σ 9*T) (resG.eval σ)
  b : Tiny134 O T (resB.eval σ)
  c : Tiny134 O T (resC.eval σ)
  f : Tiny134 O T (resF.eval σ)

structure Inputs (O : ValuationSubring K) (σ : ℕ → K) (T : K) : Prop where
  p : Tiny134 O (σ 9*T) ((mapForm substJet deepRawP).eval σ)
  h : Tiny134 O (σ 9*T) ((mapForm substJet deepRawH).eval σ)
  g : Tiny134 O (σ 9*T) ((mapForm substJet deepRawG).eval σ)
  sh : Shear8 σ

structure Output (O : ValuationSubring K) (σ : ℕ → K) (T : K) : Prop where
  hm : Tiny134 O T (gapM.eval σ)
  hq : Tiny134 O T (gapQ.eval σ)
  hg : Tiny134 O T (ZeroBE.g.eval σ)
  hb : Tiny134 O T (ZeroBE.b.eval σ)
  hc : Tiny134 O T (ZeroBE.c.eval σ)
  hf : Tiny134 O T (ZeroBE.f.eval σ)

theorem removeAmp (v : Stage O R σ) {y f z : K} {b : ResidueField O}
    (p : Tiny134 O (σ 9*T) (f*y)) (fac : f=σ 9*z)
    (r : Reduces O z b) (nz : b≠0) : Tiny134 O T y := by
  rw [fac,mul_assoc] at p
  unfold Tiny134 at p
  rw [mul_div_mul_left _ _ v.nz] at p
  exact Tiny134.cancel p r nz

theorem factorP_val (σ : ℕ → K) :
    facP.eval σ=σ 9*((8:K)*σ 0^2*σ 2^2*σ 14^2) := by
  simp only [facP,factorP,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
  ring

theorem adjP_zero (sh : Shear8 σ) : adjP.eval σ=0 := by
  simp only [adjP,mul_evalHW1j,add_evalHW1j,sh.g₀,sh.g₁,sh.g₂,mul_zero,add_zero]

theorem pullP (v : Stage O R σ) (i : Inputs O σ T) (l : Defects O σ T) :
    Tiny134 O T (tapeP.exact.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have h := l.p
  rw [resP,subHW1j_eval,lhsP,mul_evalHW1j,mul_evalHW1j,lit_evalHW1j,Int.cast_one] at h
  have t := (i.p.mul (show (1:K)∈O from O.one_mem)).sub h
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := v.i
  obtain ⟨_,ra,na⟩ := v.a
  obtain ⟨_,rt,nt⟩ := v.t
  exact removeAmp v t (factorP_val σ) ((((CubicI.num O 8).mul (ri.pow 2)).mul (ra.pow 2)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))

theorem factorH_val (σ : ℕ → K) :
    facH.eval σ=σ 9*((24:K)*σ 0^1*σ 2^3*σ 14^2) := by
  simp only [facH,factorH,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
  ring

theorem adjH_zero (sh : Shear8 σ) : adjH.eval σ=0 := by
  simp only [adjH,mul_evalHW1j,add_evalHW1j,sh.g₀,sh.g₁,sh.g₂,mul_zero,add_zero]

theorem pullH (v : Stage O R σ) (i : Inputs O σ T) (l : Defects O σ T) :
    Tiny134 O T (tapeH.exact.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have h := l.h
  rw [resH,subHW1j_eval,lhsH,mul_evalHW1j,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at h
  have t := (i.h.mul (show (12:K)∈O from natCast_mem O.toSubring 12)).sub h
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := v.i
  obtain ⟨_,ra,na⟩ := v.a
  obtain ⟨_,rt,nt⟩ := v.t
  exact removeAmp v t (factorH_val σ) ((((CubicI.num O 24).mul (ri.pow 1)).mul (ra.pow 3)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))

theorem factorG_val (σ : ℕ → K) :
    facG.eval σ=σ 9*((16:K)*σ 0^2*σ 2^4*σ 14^2) := by
  simp only [facG,factorG,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
  ring

theorem adjG_zero (sh : Shear8 σ) : adjG.eval σ=0 := by
  simp only [adjG,mul_evalHW1j,add_evalHW1j,sh.g₀,sh.g₁,sh.g₂,mul_zero,add_zero]

theorem pullG (v : Stage O R σ) (i : Inputs O σ T) (l : Defects O σ T) :
    Tiny134 O T (tapeG.exact.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have h := l.g
  rw [resG,subHW1j_eval,lhsG,mul_evalHW1j,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at h
  have t := (i.g.mul (show (4:K)∈O from natCast_mem O.toSubring 4)).sub h
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := v.i
  obtain ⟨_,ra,na⟩ := v.a
  obtain ⟨_,rt,nt⟩ := v.t
  exact removeAmp v t (factorG_val σ) ((((CubicI.num O 16).mul (ri.pow 2)).mul (ra.pow 4)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))

theorem pullM (v : Stage O R σ) (i : Inputs O σ T) (l : Defects O σ T) :
    Tiny134 O T (gapM.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have c := pullP v i l
  change Tiny134 O T (coefMP.eval σ*gapM.eval σ+adjP.eval σ) at c
  rw [adjP_zero i.sh,add_zero] at c
  have k : Reduces O (coefMP.eval σ) (-4) := by
    simpa only [Int.cast_neg,Int.cast_ofNat] using constant6 v (f:=coefMP) (-4) (by decide +kernel)
  exact c.cancel k (by norm_num)

theorem pullD (l : DeepMotion h O η σ) (tan : Tangent69 h O η)
    (hm : Tiny134 O T (gapM.eval σ)) : Tiny134 O T (gapD.eval σ) := by
  have ok : goodAS mSol=true := by decide +kernel
  rw [gapM,subHW1j_eval,atom_evalHW1j] at hm
  have d := hm.rate tan one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self tan.ne];exact Reduces.one O)
    (sub_mem l.old.ih (prefixMem l.old.inside ok))
  rw [map_sub,mul_sub,l.old.dh,diff_specAS l.drive _ ok] at d
  rw [gapD,subHW1j_eval,atom_evalHW1j]
  exact d

theorem pullQ (v : Stage O R σ) (i : Inputs O σ T) (l : Defects O σ T)
    (md : Tiny134 O T (gapD.eval σ)) (mm : Tiny134 O T (gapM.eval σ)) :
    Tiny134 O T (gapQ.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have e := pullH v i l
  change Tiny134 O T (coefHD.eval σ*gapD.eval σ+coefHM.eval σ*gapM.eval σ+
    (coefHQ.eval σ*gapQ.eval σ+adjH.eval σ)) at e
  rw [adjH_zero i.sh,add_zero] at e
  have k : Reduces O (coefHQ.eval σ) 24 := by
    simpa only [Int.cast_ofNat] using constant6 v (f:=coefHQ) 24 (by decide +kernel)
  have z := e.sub ((md.mul (member131 v.mem coefHD)).add (mm.mul (member131 v.mem coefHM)))
  rw [add_sub_cancel_left] at z
  exact z.cancel k (by norm_num)

theorem pullRow (v : Stage O R σ) (i : Inputs O σ T) (l : Defects O σ T)
    (md : Tiny134 O T (gapD.eval σ)) (mm : Tiny134 O T (gapM.eval σ))
    (mq : Tiny134 O T (gapQ.eval σ)) : Tiny134 O T (g.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have e := pullG v i l
  change Tiny134 O T (coefGD.eval σ*gapD.eval σ+coefGM.eval σ*gapM.eval σ+
    (coefGQ.eval σ*gapQ.eval σ+((Form65.lit 4).eval σ*g.eval σ+adjG.eval σ))) at e
  rw [adjG_zero i.sh,add_zero,←add_assoc,lit_evalHW1j,Int.cast_ofNat] at e
  have z := e.sub (((md.mul (member131 v.mem coefGD)).add (mm.mul (member131 v.mem coefGM))).add
    (mq.mul (member131 v.mem coefGQ)))
  rw [add_sub_cancel_left] at z
  exact z.cancel (CubicI.num O 4) (by norm_num)

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
