import FixBJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open ZeroBE CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

structure LowerG (O : ValuationSubring K) (σ : ℕ → K) (T : K) : Prop where
  p : Tiny134 O (σ 9*T) (resP.eval σ)
  h : Tiny134 O (σ 9*T) (resH.eval σ)
  g : Tiny134 O (σ 9*T) (resG.eval σ)
  b : Tiny134 O T (resB.eval σ)


theorem pullBJP (v : Stage O R σ) (i : Inputs O σ T) (l : LowerG O σ T) :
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

theorem pullBJH (v : Stage O R σ) (i : Inputs O σ T) (l : LowerG O σ T) :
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

theorem pullBJG (v : Stage O R σ) (i : Inputs O σ T) (l : LowerG O σ T) :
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

theorem pullBJM (v : Stage O R σ) (i : Inputs O σ T) (l : LowerG O σ T) :
    Tiny134 O T (ZeroBE.gapM.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have c := pullBJP v i l
  change Tiny134 O T (coefMP.eval σ*ZeroBE.gapM.eval σ+ZeroBE.adjP.eval σ) at c
  rw [adjP_zero i.sh,add_zero] at c
  have k : Reduces O (coefMP.eval σ) (-4) := by
    simpa only [Int.cast_neg,Int.cast_ofNat] using constant6 v (f:=coefMP) (-4) (by decide +kernel)
  exact c.cancel k (by norm_num)

theorem pullBJQ (v : Stage O R σ) (i : Inputs O σ T) (l : LowerG O σ T)
    (md : Tiny134 O T (ZeroBE.gapD.eval σ)) (mm : Tiny134 O T (ZeroBE.gapM.eval σ)) :
    Tiny134 O T (ZeroBE.gapQ.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have e := pullBJH v i l
  change Tiny134 O T (coefHD.eval σ*ZeroBE.gapD.eval σ+coefHM.eval σ*ZeroBE.gapM.eval σ+
    (coefHQ.eval σ*ZeroBE.gapQ.eval σ+ZeroBE.adjH.eval σ)) at e
  rw [adjH_zero i.sh,add_zero] at e
  have k : Reduces O (coefHQ.eval σ) 24 := by
    simpa only [Int.cast_ofNat] using constant6 v (f:=coefHQ) 24 (by decide +kernel)
  have z := e.sub ((md.mul (member131 v.mem coefHD)).add (mm.mul (member131 v.mem coefHM)))
  rw [add_sub_cancel_left] at z
  exact z.cancel k (by norm_num)

theorem pullBJRow (v : Stage O R σ) (i : Inputs O σ T) (l : LowerG O σ T)
    (md : Tiny134 O T (ZeroBE.gapD.eval σ)) (mm : Tiny134 O T (ZeroBE.gapM.eval σ))
    (mq : Tiny134 O T (ZeroBE.gapQ.eval σ)) : Tiny134 O T (g.eval σ) := by
  letI : CharZero (ResidueField O) := v.co.characteristic
  have e := pullBJG v i l
  change Tiny134 O T (coefGD.eval σ*ZeroBE.gapD.eval σ+coefGM.eval σ*ZeroBE.gapM.eval σ+
    (coefGQ.eval σ*ZeroBE.gapQ.eval σ+((Form65.lit 4).eval σ*g.eval σ+ZeroBE.adjG.eval σ))) at e
  rw [adjG_zero i.sh,add_zero,←add_assoc,lit_evalHW1j,Int.cast_ofNat] at e
  have z := e.sub (((md.mul (member131 v.mem coefGD)).add (mm.mul (member131 v.mem coefGM))).add
    (mq.mul (member131 v.mem coefGQ)))
  rw [add_sub_cancel_left] at z
  exact z.cancel (CubicI.num O 4) (by norm_num)

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
