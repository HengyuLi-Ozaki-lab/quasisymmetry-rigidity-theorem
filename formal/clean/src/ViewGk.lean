import WeightGk
import ShiftGk
import AssembleGi
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe
open FastGg.Taylor (Params Curve Frame Near Tilt Drift Small View point)
open FastGj (phase0 phase3 phase4 phase5 phase6 phase7 phase8 phase9 phase10 phase11 phase12 phase13 phase14 guide force fault2 fault3 fault4 fault5)
open FastGi (Run)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 155000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d w U V J N A1 A2 A3 A4 A5 : ℂ}

open FastGg (seriesVec)
open FastGi (unitR unitH unitJ)
noncomputable def readings (q : Params) (N : ℂ) (s Z : K) (Xv Tv : ℕ → K) :=
  seriesVec s (c q.B) (c q.D) (c N) Z Xv Tv
noncomputable def ideal (q : Params) (s : K) (i : ℕ) := (guide i).atK q s

structure Identities (O : ValuationSubring K) (s : K) (q : Params) : Prop where
  rowR : Small O s (unitR.read (ideal q s)-mon s 3 (fault3.start q))
  rowH : Small O s (unitH.read (ideal q s))
  rowJ : Small O s (unitJ.read (ideal q s)-mon s 4 (fault4.start q)-mon s 5 (fault5.start q))
  rowZ : Small O s (-2*phase5.atK q s*phase4.rate.atK q s-(1+(70/3)*s+c q.B*s^2)+
    phase4.atK q s*phase4.atK q s+2*s*phase10.atK q s-mon s 2 (fault2.start q))
  moveX0 : Small O s (phase6.atK q s+2*phase5.atK q s*phase5.rate.atK q s)
  moveX1 : Small O s (phase7.atK q s+2*phase5.atK q s*phase6.rate.atK q s)
  moveX2 : Small O s (phase8.atK q s+2*phase5.atK q s*phase7.rate.atK q s)
  moveX3 : Small O s (phase9.atK q s+2*phase5.atK q s*phase8.rate.atK q s)
  moveT0 : Small O s (phase11.atK q s+2*phase5.atK q s*phase10.rate.atK q s)
  moveT1 : Small O s (phase12.atK q s+2*phase5.atK q s*phase11.rate.atK q s)
  moveT2 : Small O s (phase13.atK q s+2*phase5.atK q s*phase12.rate.atK q s)
  moveT3 : Small O s (phase14.atK q s+2*phase5.atK q s*phase13.rate.atK q s)

theorem advance {u v : K} (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (M : Drift p s (Xv 0-phase5.atK q s) U) (z y : Curve) (mu : u∈intrinsic h)
    (du : δ u=c w*v) (e : Small O s (y.atK q s+2*phase5.atK q s*z.rate.atK q s))
    (D : Drift p s (u-z.atK q s) J) :
    Drift p s (v-y.atK q s) (-d*J) := by
  have r := (shift f a z mu D M).sub
    (Drift.negligible p f.sn (as_member f.sm) a.M5 e)
  rw [du,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr f.nw),sub_zero,add_sub_add_right_eq_sub] at r
  exact r

theorem first (f : Run h O s w q Z Xv Tv)
    (M : Position p s q N Z Xv Tv U V J A1 A2 A3 A4 A5) (d : ℂ)
    (i : ℕ) (hi : i<4) :
    View p s (slots q d U V J A1) (packed (readings q N s Z Xv Tv) i) (packed (ideal q s) i) (scheme i) := by
  have nz := nz q d U V J A1
  have at1 (z : K) : z/((1:ℕ):K)=z := by rw [Nat.cast_one,div_one]
  interval_cases i
  · change View _ _ _ s (s/((1:ℕ):K)) (.lit 0)
    rw [at1]
    exact ⟨0,0,Tilt.exactBase p (Near.same _ _),
      by simpa only [Nat.cast_zero] using Correct.lit (slots q d U V J A1) 0,
      by simpa only [Nat.cast_zero] using Correct.lit (slots q d U V J A1) 0⟩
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
  · change View _ _ _ (s*c N) ((s/((1:ℕ):K))*phase3.atK q s) (.ofTerms (.lit 0) (.atom 9))
    rw [at1,phase3.frozen q s nominal]
    apply View.terms nz
    change Tilt _ _ _ _ ((0:ℕ):ℂ) A1
    rw [Nat.cast_zero]
    refine ⟨⟨_,f.co _,by rw [show c 0=0 by exact map_zero _,zero_add]⟩,?_⟩
    have e := M.e1
    unfold mon error1 c at e
    rw [pow_one,map_sub,mul_sub] at e
    exact e

theorem comparisons (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (L : Identities O s q) (M : Position p s q N Z Xv Tv U V J A1 A2 A3 A4 A5) :
    ∀ i, View p s (slots q d U V J A1) (packed (readings q N s Z Xv Tv) i)
      (packed (ideal q s) i) (scheme i) := by
  intro i
  by_cases k : i<4
  · exact first f M d i k
  have ms := as_member f.sm
  have neX (i : ℕ) (q' : Curve) (a0 : q'.start q=(if i=0 then 1/2 else 0))
      (D : Drift p s (Xv i-q'.atK q s) ((-d)^i*U)) :
      View p s (slots q d U V J A1) (Xv i) (q'.atK q s) (xCoeff i) :=
    xView q V J A1 i ⟨by rw [←a0];exact q'.near q f.co ms,D⟩
  have neT (i : ℕ) (q' : Curve) (a0 : q'.start q=(if i=0 then q.N else 0))
      (D : Drift p s (Tv i-q'.atK q s) ((-d)^i*V)) :
      View p s (slots q d U V J A1) (Tv i) (q'.atK q s) (tCoeff i) :=
    tView q U J A1 i ⟨by rw [←a0];exact q'.near q f.co ms,D⟩
  have x1 := advance f a M.du phase5 phase6 (f.mx 0) (f.dx 0) L.moveX0 M.du
  have x2 := advance f a M.du phase6 phase7 (f.mx 1) (f.dx 1) L.moveX1 x1
  have x3 := advance f a M.du phase7 phase8 (f.mx 2) (f.dx 2) L.moveX2 x2
  have x4 := advance f a M.du phase8 phase9 (f.mx 3) (f.dx 3) L.moveX3 x3
  have t1 := advance f a M.du phase10 phase11 (f.mt 0) (f.dt 0) L.moveT0 M.dv
  have t2 := advance f a M.du phase11 phase12 (f.mt 1) (f.dt 1) L.moveT1 t1
  have t3 := advance f a M.du phase12 phase13 (f.mt 2) (f.dt 2) L.moveT2 t2
  have t4 := advance f a M.du phase13 phase14 (f.mt 3) (f.dt 3) L.moveT3 t3

  by_cases j : i≤13
  · have l : 4 ≤ i := by omega
    interval_cases i
    · change View _ _ _ Z (phase4.atK q s) (.ofTerms (.lit 1) (.atom 8))
      apply View.terms (nz q d U V J A1)
      change Tilt _ _ _ _ ((1:ℕ):ℂ) J
      rw [Nat.cast_one]
      exact ⟨by rw [←start4 q];exact phase4.near q f.co ms,M.dz⟩
    · exact neX 0 phase5 (start5 q) (by simpa only [pow_zero,one_mul] using M.du)
    · exact neX 1 phase6 (start6 q) (by rw [show (-d)^1*U=-d*(U) by ring];exact x1)
    · exact neX 2 phase7 (start7 q) (by rw [show (-d)^2*U=-d*(-d*(U)) by ring];exact x2)
    · exact neX 3 phase8 (start8 q) (by rw [show (-d)^3*U=-d*(-d*(-d*(U))) by ring];exact x3)
    · exact neX 4 phase9 (start9 q) (by rw [show (-d)^4*U=-d*(-d*(-d*(-d*(U)))) by ring];exact x4)
    · exact neT 0 phase10 (start10 q) (by simpa only [pow_zero,one_mul] using M.dv)
    · exact neT 1 phase11 (start11 q) (by rw [show (-d)^1*V=-d*(V) by ring];exact t1)
    · exact neT 2 phase12 (start12 q) (by rw [show (-d)^2*V=-d*(-d*(V)) by ring];exact t2)
    · exact neT 3 phase13 (start13 q) (by rw [show (-d)^3*V=-d*(-d*(-d*(V))) by ring];exact t3)
  unfold packed readings seriesVec ideal guide scheme
  repeat' rw [if_neg (by omega)]
  exact neT 4 phase14 (start14 q) (by rw [show (-d)^4*V=-d*(-d*(-d*(-d*(V)))) by ring];exact t4)

end QSR.Integration.Ord.AxisField.Lower.FastGk
