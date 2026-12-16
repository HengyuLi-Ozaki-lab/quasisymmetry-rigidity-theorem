import ScatterBG
import ScaledBB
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

open FourthAT
noncomputable def readSlotBG (j : ℕ) : Form65 :=
  if j=0 then (.atom 2) else
  if j=1 then (.atom 3) else
  if j=2 then (.atom 4) else
  if j=3 then (.atom 1) else
  if j=4 then (.atom 14) else
  if j=5 then (.atom 5) else
  if j=6 then (.atom 6) else
  if j=7 then (.atom 7) else
  if j=8 then (.atom 8) else
  if j=9 then x0AG else
  if j=10 then x1AG else
  if j=11 then x2AG else
  if j=12 then x3AG else
  if j=13 then v0AG else
  if j=14 then v1AG else
  if j=15 then v2AG else
  if j=16 then v3AG else
  if j=17 then (.atom 22) else
  if j=18 then (.atom 23) else
  if j=19 then (.atom 24) else
  if j=20 then (.atom 25) else
  if j=21 then (.atom 26) else
  if j=22 then (.atom 27) else
  if j=23 then (.atom 28) else
  if j=24 then (.atom 29) else
  .lit 0

noncomputable def cellBG : FourthAT.Expr → Form65 :=
  @FourthAT.Expr.rec (fun _ => Form65) readSlotBG (fun n => .lit n)
    (fun _ _ p q => .add p q) (fun _ _ p q => .mul p q)
    (fun _ p => negHW1j p) (fun _ n p => powHW1j p n)

theorem cellBG_eval (e : FourthAT.Expr) (σ : ℕ → K) :
    (cellBG e).eval σ=e.eval (fun j => (readSlotBG j).eval σ) := by
  induction e with
  | atom j => rfl
  | lit n =>
    change ((n:ℤ):K)=(n:K);rw [Int.cast_natCast]
  | add a b ha hb =>
    change (cellBG a).eval σ + (cellBG b).eval σ=_
    rw [ha,hb];rfl
  | mul a b ha hb =>
    change (cellBG a).eval σ * (cellBG b).eval σ=_
    rw [ha,hb];rfl
  | neg a h =>
    change (negHW1j (cellBG a)).eval σ=_
    rw [negHW1j_eval,h];rfl
  | pow a n h =>
    change (powHW1j (cellBG a) n).eval σ=_
    rw [powHW1j_eval,h];rfl

theorem inputsBG (h : Ready u m) (r : Remaining) (σ : ℕ → K) :
    (fun j => (readSlotBG j).eval (FourthAT.scatter h r σ)) =
      FourthAT.scaling (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0AG.eval σ) (x1AG.eval σ) (x2AG.eval σ) (x3AG.eval σ) (v0AG.eval σ) (v1AG.eval σ) (v2AG.eval σ) (v3AG.eval σ) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2)) (realInclusion (r.f₃ 3)) (realInclusion (r.n₂)) := by
  funext j
  by_cases a : 25 ≤ j
  · rw [FourthAT.scaling_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j a]
    have l (k : ℕ) (hk : k<25) : j≠k := by omega
    simp only [readSlotBG,if_neg (l 0 (by decide)),if_neg (l 1 (by decide)),if_neg (l 2 (by decide)),if_neg (l 3 (by decide)),if_neg (l 4 (by decide)),if_neg (l 5 (by decide)),if_neg (l 6 (by decide)),if_neg (l 7 (by decide)),if_neg (l 8 (by decide)),if_neg (l 9 (by decide)),if_neg (l 10 (by decide)),if_neg (l 11 (by decide)),if_neg (l 12 (by decide)),if_neg (l 13 (by decide)),if_neg (l 14 (by decide)),if_neg (l 15 (by decide)),if_neg (l 16 (by decide)),if_neg (l 17 (by decide)),if_neg (l 18 (by decide)),if_neg (l 19 (by decide)),if_neg (l 20 (by decide)),if_neg (l 21 (by decide)),if_neg (l 22 (by decide)),if_neg (l 23 (by decide)),if_neg (l 24 (by decide)),lit_evalHW1j,Int.cast_zero]
  have hj : j ≤ 24 := by omega
  interval_cases j <;> rfl

noncomputable def rowBG (p : Form65) (q : FourthAT.Expr) : Form65 :=
  .add (.mul (.atom 14) (mapForm substJet p))
    (.mul (powHW1j (mapForm substJet localStep) 4) (mapForm substJet (cellBG q)))

theorem rowBG_read (a : Physical h s O r σ) (co : ConstantsIn O) (p : Form65)
    (q : FourthAT.Expr) :
    (rowBG p q).eval (liftJet h s (FourthAT.scatter h r σ)) =
      ((X h)⁻¹*k h^2)*p.eval (FourthAT.scatter h r σ) +
        ((X h)⁻¹)^4*q.eval (FourthAT.scaling (σ 2) (σ 3) (σ 4) (σ 1) (σ 14) (σ 5) (σ 6) (σ 7) (σ 8) (x0AG.eval σ) (x1AG.eval σ) (x2AG.eval σ) (x3AG.eval σ) (v0AG.eval σ) (v1AG.eval σ) (v2AG.eval σ) (v3AG.eval σ) (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2)) (realInclusion (r.f₃ 3)) (realInclusion (r.n₂))) := by
  have C := a.scatter co
  have l := C.law
  let τ := liftJet h s (FourthAT.scatter h r σ)
  have e : (fun j => (substJet j).eval τ)=FourthAT.scatter h r σ := l.ext.read l.ns l.nt
  have v : τ 14 = (X h)⁻¹*k h^2 := l.ext.temp
  change (rowBG p q).eval τ=_
  rw [rowBG,add_evalHW1j,mul_evalHW1j,mul_evalHW1j,atom_evalHW1j,powHW1j_eval,
    evalMap,evalMap,evalMap,e,v,localStep_eval,C.old.at9,cellBG_eval,inputsBG]

end QSR.Integration.Ord.AxisField.Lower.OriginAS
