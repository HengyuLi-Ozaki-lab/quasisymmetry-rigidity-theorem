import DriftGh
import AdvanceXGg
import AdvanceTGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGh
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg FastGg.Taylor
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d U V J : ℂ}

noncomputable def readings (q : Params) (s Z : K) (Xv Tv : ℕ → K) :=
  seriesVec s (c q.B) (c q.D) (c q.N) Z Xv Tv

noncomputable def ideal (q : Params) (s : K) (i : ℕ) := (guide i).atK q s

theorem first (q : Params) (s : K) (d U V : ℂ) (p : Probe h O) (Z : K) (Xv Tv : ℕ → K)
    (i : ℕ) (hi : i<4) :
    View p s (slots q d U V) (readings q s Z Xv Tv i) (ideal q s i) (scheme i) := by
  have nz := Taylor.nz q d U V
  have at1 (z : K) : z/((1:ℕ):K)=z := by rw [Nat.cast_one,div_one]
  interval_cases i
  · change View _ _ _ s (s/((1:ℕ):K)) (.lit 0)
    rw [at1]
    exact ⟨0,0,Tilt.exactBase p (Near.same _ _),
      by simpa only [Nat.cast_zero] using Correct.lit (slots q d U V) 0,
      by simpa only [Nat.cast_zero] using Correct.lit (slots q d U V) 0⟩
  · change View _ _ _ (c q.B) (c q.B/((1:ℕ):K)) (.ofTerms (.atom 3) (.lit 0))
    rw [at1]
    apply View.terms nz
    change Tilt _ _ _ _ q.B ((0:ℕ):ℂ)
    rw [Nat.cast_zero]
    exact Tilt.exactBase p (Near.fixed _ _ _)
  · change View _ _ _ (c q.D) (c q.D/((1:ℕ):K)) (.ofTerms (.atom 4) (.lit 0))
    rw [at1]
    apply View.terms nz
    change Tilt _ _ _ _ q.D ((0:ℕ):ℂ)
    rw [Nat.cast_zero]
    exact Tilt.exactBase p (Near.fixed _ _ _)
  · change View _ _ _ (c q.N) (c q.N/((1:ℕ):K)) (.ofTerms (.atom 5) (.lit 0))
    rw [at1]
    apply View.terms nz
    change Tilt _ _ _ _ q.N ((0:ℕ):ℂ)
    rw [Nat.cast_zero]
    exact Tilt.exactBase p (Near.fixed _ _ _)

theorem comparisons (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (M : Drift p s (Xv 0-phase5.atK q s) U)
    (T : Drift p s (Tv 0-phase10.atK q s) V)
    (D : Drift p s (Z-phase4.atK q s) 0) :
    ∀ i, View p s (slots q d U V) (readings q s Z Xv Tv i) (ideal q s i) (scheme i) := by
  intro i
  by_cases k : i<4
  · exact first _ _ _ _ _ _ _ _ _ i k
  have ms := as_member f.sm
  have neX (i : ℕ) (q' : Curve) (a0 : q'.start q=(if i=0 then 7/16 else 0))
      (D : Drift p s (Xv i-q'.atK q s) ((-d)^i*U)) :
      View p s (slots q d U V) (Xv i) (q'.atK q s) (xCoeff i) :=
    xView q V i ⟨by rw [←a0];exact q'.near q f.co ms,D⟩
  have neT (i : ℕ) (q' : Curve) (a0 : q'.start q=(7/16)^i)
      (D : Drift p s (Tv i-q'.atK q s) (rateT d U V i)) :
      View p s (slots q d U V) (Tv i) (q'.atK q s) (tCoeff i) :=
    tView q d U V i ⟨by rw [←a0];exact q'.near q f.co ms,D⟩
  have x1 := xStep f a M 0 phase5 phase6 (moveX0 f.frame) M
  have x2 := xStep f a M 1 phase6 phase7 (moveX1 f.frame) x1
  have x3 := xStep f a M 2 phase7 phase8 (moveX2 f.frame) x2
  have x4 := xStep f a M 3 phase8 phase9 (moveX3 f.frame) x3
  have h0 : phase10.start q=(7/16)^0 := by rw [pow_zero,start10]
  have h1 : phase11.start q=(7/16)^1 := by rw [pow_one,start11]
  have h2 : phase12.start q=(7/16)^2 := by rw [start12];norm_num
  have h3 : phase13.start q=(7/16)^3 := by rw [start13];norm_num
  have h4 : phase14.start q=(7/16)^4 := by rw [start14];norm_num
  have t1 := tStep f a M 0 phase10 phase11 (moveT0 f.frame) h0 T
  have t2 := tStep f a M 1 phase11 phase12 (moveT1 f.frame) h1 t1
  have t3 := tStep f a M 2 phase12 phase13 (moveT2 f.frame) h2 t2
  have t4 := tStep f a M 3 phase13 phase14 (moveT3 f.frame) h3 t3
  by_cases j : i≤13
  · have l : 4 ≤ i := by omega
    interval_cases i
    · change View _ _ _ Z (phase4.atK q s) (.lit 1)
      have t : Tilt p s Z (phase4.atK q s) 1 0 :=
        ⟨by rw [←start4 q];exact phase4.near q f.co ms,D⟩
      exact ⟨1,0,t,by simpa only [Nat.cast_one] using Correct.lit (slots q d U V) 1,
        by simpa only [Nat.cast_zero] using Correct.lit (slots q d U V) 0⟩
    · exact neX 0 phase5 (start5 q) (by simpa only [pow_zero,one_mul] using M)
    · exact neX 1 phase6 (start6 q) (by simpa only [pow_one] using x1)
    · exact neX 2 phase7 (start7 q) (by rw [show (-d)^2*U= -d*(-d*U) by ring];exact x2)
    · exact neX 3 phase8 (start8 q) (by rw [show (-d)^3*U= -d*(-d*(-d*U)) by ring];exact x3)
    · exact neX 4 phase9 (start9 q) (by rw [show (-d)^4*U= -d*(-d*(-d*(-d*U))) by ring];exact x4)
    · exact neT 0 phase10 h0 T
    · exact neT 1 phase11 h1 t1
    · exact neT 2 phase12 h2 t2
    · exact neT 3 phase13 h3 t3
  unfold readings seriesVec ideal guide scheme
  repeat' rw [if_neg (by omega)]
  exact neT 4 phase14 h4 t4

end QSR.Integration.Ord.AxisField.Lower.FastGh
