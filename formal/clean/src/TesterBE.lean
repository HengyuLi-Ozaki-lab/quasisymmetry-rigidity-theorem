import FrameBE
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
variable {O : ValuationSubring K} {σ : ℕ → K} {ρ R S : K} {a b j k m n : ℕ}
variable {u v x y : K} {p q : Raw}

noncomputable def weighted (v : Bool) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun i u _ t => if dark 0 i=v then .node i u t else t)
noncomputable def mix (n : ℕ) (p q : Raw) :=
  (product n (weighted true p) q).plus
    ((product n (weighted true q) (weighted false p)).plus
      ((weighted false p).fast (weighted false q)))
noncomputable def pairM (n : ℕ) (p q : Form65) :=
  Chunk.mk (p.code.ok && q.code.ok && decide (p.code.b+q.code.b<65536))
    (p.code.b+q.code.b) (mix n p.code.p q.code.p)
noncomputable def readM (n : ℕ) : Tape → Chunk :=
  @Tape.rec (fun _ => Chunk) Chunk.read (pairM n)
    (fun _ _ x y => x.add y) (fun _ _ x y => x.sub y)
noncomputable def leave (n k : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun i u _ t => if n+2*k < cost i ∧ dark k i=true then t else .node i u t)
noncomputable def cleanM (n : ℕ) (t : Tape) :=
  (readM n t).ok && Pack.empty (imag131 (leave n 0 (readM n t).body))
noncomputable def outerM (n : ℕ) (x f : Form65) (t : Tape) :=
  x.code.p.plus (Raw.times 0 (-1) (f.code.p.fast (readM n t).body))
noncomputable def verifyM (n : ℕ) (x f : Form65) (t : Tape) :=
  x.code.ok && f.code.ok && (readM n t).ok &&
    decide (f.code.b+(readM n t).deg<65536) &&
    Pack.empty (imag131 (leave n 1 (outerM n x f t)))

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
