import ArcBJ
import PowerBJ
import StepsBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
attribute [local instance] czW1f
namespace CornerBJ
open CornerBF ZeroBE CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ θ T : K} {σ : ℕ → K}

structure Rows (O : ValuationSubring K) (σ : ℕ → K) (T : K) : Prop where
  g : Tiny134 O T (ZeroBE.g.eval σ)
  b : Tiny134 O T (ZeroBE.b.eval σ)
  c : Tiny134 O T (rowC.eval σ)
  f : Tiny134 O T (rowF.eval σ)

theorem readSub (σ : ℕ → K) (p q : Tape) :
    (Tape.sub p q).exact.eval σ=p.exact.eval σ-q.exact.eval σ :=
  subHW1j_eval _ _ _

theorem readTerm (σ : ℕ → K) (p : Form65) (n : ℤ) :
    (Tape.term (.mul (.lit n) p)).exact.eval σ=(n:K)*p.eval σ := rfl

theorem readPair (σ : ℕ → K) (p q : Form65) :
    (Tape.pair p q).exact.eval σ=p.eval σ*q.eval σ := rfl

theorem identityB (σ : ℕ → K) :
    resB.eval σ=12*(D6 ZeroBE.g).eval σ-dBM.eval σ*ZeroBE.gapM.eval σ-dBQ.eval σ*ZeroBE.gapQ.eval σ-
      dBG.eval σ*ZeroBE.g.eval σ-dBB.eval σ*ZeroBE.b.eval σ-12*ZeroBE.b.eval σ := by
  delta resB tapeB; simp only [readSub,readTerm,readPair,Int.cast_ofNat]

theorem identityC (σ : ℕ → K) :
    errC.eval σ=108*(D6 ZeroBE.b).eval σ-dCM.eval σ*ZeroBE.gapM.eval σ-dCQ.eval σ*ZeroBE.gapQ.eval σ-
      dCG.eval σ*ZeroBE.g.eval σ-dCB.eval σ*ZeroBE.b.eval σ-12*rowC.eval σ := by
  have e : resC.eval σ=108*(D6 ZeroBE.b).eval σ-dCM.eval σ*ZeroBE.gapM.eval σ-dCQ.eval σ*ZeroBE.gapQ.eval σ-
      dCG.eval σ*ZeroBE.g.eval σ-dCB.eval σ*ZeroBE.b.eval σ-12*ZeroBE.c.eval σ := by
    delta resC tapeC; simp only [readSub,readTerm,readPair,Int.cast_ofNat]
  rw [errC,subHW1j_eval,e,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,rowC,add_evalHW1j,mul_add,sub_add_eq_sub_sub]

theorem changeF (a b c d e f g u v w : K) :
    4*a-b-c-d-e-48*f-4*g+4*(u-12*v)-4*w=
      4*(a+u)-b-c-d-e-48*(f+v)-4*(g+w) := by ring

theorem exactF (σ : ℕ → K) : resF.eval σ=4*(D6 ZeroBE.c).eval σ-dFM.eval σ*ZeroBE.gapM.eval σ-dFQ.eval σ*ZeroBE.gapQ.eval σ-
      dFG.eval σ*ZeroBE.g.eval σ-dFB.eval σ*ZeroBE.b.eval σ-48*ZeroBE.c.eval σ-4*ZeroBE.f.eval σ := by
    delta resF tapeF; simp only [readSub,readTerm,readPair,Int.cast_ofNat]

theorem derSum (p q : Form65) (σ : ℕ → K) :
    (D6 (.add p q)).eval σ = (D6 p).eval σ+(D6 q).eval σ := rfl

theorem derC (σ : ℕ → K) :
    (D6 rowC).eval σ=(D6 ZeroBE.c).eval σ+(D6 fixC).eval σ :=
  derSum ZeroBE.c fixC σ

theorem valC (σ : ℕ → K) : rowC.eval σ=ZeroBE.c.eval σ+fixC.eval σ := by rw [rowC,add_evalHW1j]
theorem valF (σ : ℕ → K) : rowF.eval σ=ZeroBE.f.eval σ+fixF.eval σ := by rw [rowF,add_evalHW1j]

theorem fCorr (σ : ℕ → K) :
    errF.eval σ=resF.eval σ+4*((D6 fixC).eval σ-12*fixC.eval σ)-4*fixF.eval σ := by
  rw [errF,subHW1j_eval,add_evalHW1j,mul_evalHW1j,subHW1j_eval,mul_evalHW1j,mul_evalHW1j]
  rw [lit_evalHW1j,lit_evalHW1j,Int.cast_ofNat,Int.cast_ofNat]

theorem identityF (σ : ℕ → K) :
    errF.eval σ=4*(D6 rowC).eval σ-dFM.eval σ*ZeroBE.gapM.eval σ-dFQ.eval σ*ZeroBE.gapQ.eval σ-
      dFG.eval σ*ZeroBE.g.eval σ-dFB.eval σ*ZeroBE.b.eval σ-48*rowC.eval σ-4*rowF.eval σ := by
  rw [derC,valC,valF,fCorr,exactF]
  exact changeF _ _ _ _ _ _ _ _ _ _

end CornerBJ
end QSR.Integration.Ord.AxisField.Lower.OriginAS
