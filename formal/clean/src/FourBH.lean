import GapBH
import CheckBBE
import CheckCBE
import CheckFBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {η : K} {co : ConstantsIn O}

open CutBB
theorem readSub (σ : ℕ → K) (p q : Tape) :
    (Tape.sub p q).exact.eval σ=p.exact.eval σ-q.exact.eval σ :=
  subHW1j_eval _ _ _

theorem Source.solveB (s : Source O ρ θ σ τ) (t : Tangent69 h O η) (l : DeepMotion h O η σ)
    (mM : Matched O θ (ρ^9) (gapM.eval σ) (gapM.eval τ))
    (mQ : Matched O θ (ρ^9) (gapQ.eval σ) (gapQ.eval τ))
    (mJ : Matched O θ (ρ^9) (ZeroBE.g.eval σ) (ZeroBE.g.eval τ)) :
    Matched O θ (ρ^9) (ZeroBE.b.eval σ) (ZeroBE.b.eval τ) := by
  have w := s.toCoupled
  have eq := w.fromTape cleanB
  simp only [tapeB,readSub] at eq
  change Matched _ _ _ ((Form65.lit 12).eval σ*(D6 ZeroBE.g).eval σ-dBM.eval σ*gapM.eval σ-dBQ.eval σ*gapQ.eval σ-dBG.eval σ*ZeroBE.g.eval σ-dBB.eval σ*ZeroBE.b.eval σ-(Form65.lit 12).eval σ*ZeroBE.b.eval σ)
    ((Form65.lit 12).eval τ*(D6 ZeroBE.g).eval τ-dBM.eval τ*gapM.eval τ-dBQ.eval τ*gapQ.eval τ-dBG.eval τ*ZeroBE.g.eval τ-dBB.eval τ*ZeroBE.b.eval τ-(Form65.lit 12).eval τ*ZeroBE.b.eval τ) at eq
  have v := (w.transJ t l mJ).mul (s.numeral 12 (by decide)).near
  have u := ((v.sub (mM.mul (w.bound dBM))).sub (mQ.mul (w.bound dBQ))).sub (mJ.mul (w.bound dBG))
  have emp (χ : ℕ → K) : dBB.eval χ=0 := by delta dBB; rw [lit_evalHW1j,Int.cast_zero]
  rw [emp,emp,zero_mul,zero_mul,sub_zero,sub_zero] at eq
  exact (s.numeral 12 (by decide)).strip (eq.push u)

theorem Source.solveC (s : Source O ρ θ σ τ) (t : Tangent69 h O η) (l : DeepMotion h O η σ)
    (mM : Matched O θ (ρ^9) (gapM.eval σ) (gapM.eval τ))
    (mQ : Matched O θ (ρ^9) (gapQ.eval σ) (gapQ.eval τ))
    (mJ : Matched O θ (ρ^9) (ZeroBE.g.eval σ) (ZeroBE.g.eval τ))
    (mB : Matched O θ (ρ^9) (ZeroBE.b.eval σ) (ZeroBE.b.eval τ)) :
    Matched O θ (ρ^9) (ZeroBE.c.eval σ) (ZeroBE.c.eval τ) := by
  have w := s.toCoupled
  have eq := w.fromTape cleanC
  simp only [tapeC,readSub] at eq
  change Matched _ _ _ ((Form65.lit 108).eval σ*(D6 ZeroBE.b).eval σ-dCM.eval σ*gapM.eval σ-dCQ.eval σ*gapQ.eval σ-dCG.eval σ*ZeroBE.g.eval σ-dCB.eval σ*ZeroBE.b.eval σ-(Form65.lit 12).eval σ*ZeroBE.c.eval σ)
    ((Form65.lit 108).eval τ*(D6 ZeroBE.b).eval τ-dCM.eval τ*gapM.eval τ-dCQ.eval τ*gapQ.eval τ-dCG.eval τ*ZeroBE.g.eval τ-dCB.eval τ*ZeroBE.b.eval τ-(Form65.lit 12).eval τ*ZeroBE.c.eval τ) at eq
  have v := (w.transB t l mB).mul (s.numeral 108 (by decide)).near
  have u := ((v.sub (mM.mul (w.bound dCM))).sub (mQ.mul (w.bound dCQ))).sub (mJ.mul (w.bound dCG))
  exact (s.numeral 12 (by decide)).strip (eq.push (u.sub (mB.mul (w.bound dCB))))

theorem Source.solveF (s : Source O ρ θ σ τ) (t : Tangent69 h O η) (l : DeepMotion h O η σ)
    (mM : Matched O θ (ρ^9) (gapM.eval σ) (gapM.eval τ))
    (mQ : Matched O θ (ρ^9) (gapQ.eval σ) (gapQ.eval τ))
    (mJ : Matched O θ (ρ^9) (ZeroBE.g.eval σ) (ZeroBE.g.eval τ))
    (mB : Matched O θ (ρ^9) (ZeroBE.b.eval σ) (ZeroBE.b.eval τ))
    (mC : Matched O θ (ρ^9) (ZeroBE.c.eval σ) (ZeroBE.c.eval τ)) :
    Matched O θ (ρ^9) (ZeroBE.f.eval σ) (ZeroBE.f.eval τ) := by
  have w := s.toCoupled
  have eq := w.fromTape cleanF
  simp only [tapeF,readSub] at eq
  change Matched _ _ _ ((Form65.lit 4).eval σ*(D6 ZeroBE.c).eval σ-dFM.eval σ*gapM.eval σ-dFQ.eval σ*gapQ.eval σ-dFG.eval σ*ZeroBE.g.eval σ-dFB.eval σ*ZeroBE.b.eval σ-(Form65.lit 48).eval σ*ZeroBE.c.eval σ-(Form65.lit 4).eval σ*ZeroBE.f.eval σ)
    ((Form65.lit 4).eval τ*(D6 ZeroBE.c).eval τ-dFM.eval τ*gapM.eval τ-dFQ.eval τ*gapQ.eval τ-dFG.eval τ*ZeroBE.g.eval τ-dFB.eval τ*ZeroBE.b.eval τ-(Form65.lit 48).eval τ*ZeroBE.c.eval τ-(Form65.lit 4).eval τ*ZeroBE.f.eval τ) at eq
  have v := (w.transC t l mC).mul (s.numeral 4 (by decide)).near
  have u := ((v.sub (mM.mul (w.bound dFM))).sub (mQ.mul (w.bound dFQ))).sub (mJ.mul (w.bound dFG))
  exact (s.numeral 4 (by decide)).strip (eq.push ((u.sub (mB.mul (w.bound dFB))).sub (mC.mul (s.numeral 48 (by decide)).near)))

structure Four (O : ValuationSubring K) (ρ θ : K) (σ τ : ℕ → K) : Prop where
  mJ : Matched O θ (ρ^9) (ZeroBE.g.eval σ) (ZeroBE.g.eval τ)
  mB : Matched O θ (ρ^9) (ZeroBE.b.eval σ) (ZeroBE.b.eval τ)
  mC : Matched O θ (ρ^9) (ZeroBE.c.eval σ) (ZeroBE.c.eval τ)
  mF : Matched O θ (ρ^9) (ZeroBE.f.eval σ) (ZeroBE.f.eval τ)

theorem Source.four (s : Source O ρ θ σ τ) (t : Tangent69 h O η) (l : DeepMotion h O η σ) :
    Four O ρ θ σ τ := by
  have m := s.solveM
  have d := s.toCoupled.transM t l m
  have q := s.solveQ d m
  have j := s.solveG d m q
  have b := s.solveB t l m q j
  have c := s.solveC t l m q j b
  exact ⟨j,b,c,s.solveF t l m q j b c⟩

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
