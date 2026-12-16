import JointCases157
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.PackT
set_option maxHeartbeats 45000000
set_option maxRecDepth 200000

noncomputable def matchesRawU : Raw → Raw → Bool :=
  @Raw.rec (fun _ => Raw → Bool)
    (fun q => @Raw.rec (fun _ => Bool) true (fun _ _ _ _ => false) q)
    (fun i u _ go q => @Raw.rec (fun _ => Bool) false
      (fun j v t _ => (i == j) && (u == v) && go t) q)

theorem matchesRawU_spec (a b : Raw) (h : matchesRawU a b=true) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | node => exact False.elim (Bool.false_ne_true h)
  | node i u p ih =>
    cases b with
    | nil => exact False.elim (Bool.false_ne_true h)
    | node j v q =>
      change ((i == j) && (u == v) && matchesRawU p q) = true at h
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      rw [h.1.1,h.1.2,ih q h.2]

noncomputable def matchesU (a b : Data) : Bool :=
  (a.ok == b.ok) && (a.b == b.b) && (a.d == b.d) && (a.s == b.s) && matchesRawU a.p b.p

theorem matchesU_spec (a b : Data) (h : matchesU a b=true) : a=b := by
  cases a
  cases b
  simp only [matchesU,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,matchesRawU_spec _ _ h.2]

structure Staged where
  code : Term55
  data : Data
  valid : runCode code = data

namespace Staged
noncomputable def atom (n : ℕ) : Staged := ⟨.atom n, .atom n, rfl⟩
noncomputable def lit (n : ℕ) : Staged := ⟨.lit n, .lit n, rfl⟩
noncomputable def add (x y : Staged) : Staged :=
  ⟨.add x.code y.code, x.data.plus y.data, congrArg₂ Data.plus x.valid y.valid⟩
noncomputable def mul (x y : Staged) : Staged :=
  ⟨.mul x.code y.code, x.data.mul y.data, congrArg₂ Data.mul x.valid y.valid⟩
noncomputable def inv (x : Staged) : Staged :=
  ⟨.inv x.code, x.data.inverse, congrArg Data.inverse x.valid⟩
noncomputable def neg (x : Staged) : Staged :=
  ⟨.neg x.code, x.data.neg, congrArg Data.neg x.valid⟩
noncomputable def sub (x y : Staged) : Staged :=
  ⟨.sub x.code y.code, x.data.plus y.data.neg, congrArg₂ Data.plus x.valid (congrArg Data.neg y.valid)⟩
noncomputable def div (x y : Staged) : Staged :=
  ⟨.div x.code y.code, x.data.mul y.data.inverse, congrArg₂ Data.mul x.valid (congrArg Data.inverse y.valid)⟩
noncomputable def pow (x : Staged) (n : ℕ) : Staged :=
  ⟨.pow x.code n, x.data.power n, congrArg (fun d => Data.power d n) x.valid⟩

noncomputable def storeChecked (x : Staged) (v : Data) (h : matchesU x.data v = true) : Staged :=
  ⟨x.code,v,x.valid.trans (matchesU_spec _ _ h)⟩

theorem close (x : Staged) (t : Term55) (ht : RewriteW0q.same x.code t = true) :
    runCode t=x.data := by rw [← RewriteW0q.same_spec _ _ ht]; exact x.valid

end Staged

noncomputable def unpackU (n : ℕ) : ℕ → Raw → Raw :=
  @Nat.rec (fun _ => ℕ → Raw → Raw) (fun _ p => p)
    (fun _ rec t p => .node (t % 2^992)
      (Int.ofNat ((t/2^992) % 2^96) - Int.ofNat (2^95))
      (rec (t/2^1088) p)) n

end QSR.Integration.Ord.AxisField.Lower.PackT

