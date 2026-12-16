import BoundT1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
namespace PackT
variable {O : ValuationSubring K} {e : K} {σ : ℕ → K}

def Certified (O : ValuationSubring K) (e : K) (σ : ℕ → K) (p : Data) : Prop :=
  p.ok=true → ∃ v : K, Correct σ v p ∧ e^8*v∈O

theorem Scaled.remove (h : Scaled O e σ) {v : K} {d s : ℕ} (ns : s≠0)
    (a : e^(8+d)*(v*(s:K)*basis σ^d)∈O) : e^8*v∈O := by
  have sn : (s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using h.co ((s:ℂ)⁻¹)
  have he := left_ne_zero_of_mul h.nz
  have hb := right_ne_zero_of_mul h.nz
  convert O.toSubring.mul_mem (O.toSubring.mul_mem a (O.pow_mem h.units d)) inv using 1
  rw [pow_add,mul_inv_rev,mul_pow,inv_pow,inv_pow]
  field_simp <;> ring

theorem Scaled.branch (h : Scaled O e σ) {m q : Data} {v : K}
    (a : Correct σ v m) (b : Correct σ 0 q) : Certified O e σ (block m q) := by
  let n:=m.p.height
  let t:=8+(m.d+q.d)
  let u : Data := ⟨q.ok && decide (n ≤ t), q.b,q.d,q.s, q.p.high (t-n)⟩
  intro ok
  change (m.ok && (q.ok && decide (n ≤ t)) && decide (m.b+q.b<65536))=true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hm,hq,le⟩,_⟩:=ok
  obtain ⟨sm,_,em⟩:=a hm
  obtain ⟨sq,cq,eq⟩:=b hq
  rw [zero_mul,zero_mul] at eq
  let z:= u.p.meaning σ/ ((q.s:K)*basis σ^q.d)
  have nb:=right_ne_zero_of_mul h.nz
  have ez : u.p.meaning σ = z*(q.s:K)*basis σ^q.d := by
    rw [mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr sq) (pow_ne_zero _ nb))]
  have cz:Correct σ z u:=fun _=>⟨sq,Raw.high_cap cq _,ez⟩
  refine ⟨v*z,a.mul cz,?_⟩
  have hi:=h.cut q.p (t-n)
  rw [eq,zero_sub,mul_neg] at hi
  have hpos: e^(t-n)*u.p.meaning σ∈O := by simpa only [neg_neg] using O.toSubring.neg_mem hi
  have p:=O.toSubring.mul_mem (h.raw m.p n le_rfl) hpos
  rw [mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le le,em,ez] at p
  apply h.remove (d:=m.d+q.d) (mul_ne_zero sm sq)
  rw [Nat.cast_mul,pow_add (basis σ)]
  change e^t*_ ∈ O
  convert p using 1
  ring

theorem plus_ok {a b : Data} (ok : (a.plus b).ok=true) : a.ok=true ∧ b.ok=true :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable (h : Ready u m) (r : Remaining) (q : ℕ → Term55)

theorem soundT1 (s : Scaled O e (symbolW0q h r)) (z : ∀ i, readW0q h r (q i) = 0)
    (p : Plan) : Certified O e (symbolW0q h r) (compute q p) := by
  induction p with
  | leaf i v =>
    have a := runCode_spec h r (q i)
    rw [z i] at a
    exact s.branch (runCode_spec h r v) a
  | join a b ia ib =>
    intro ok
    obtain ⟨ka,kb⟩:=plus_ok (a:=compute q a) (b:=compute q b) ok
    obtain ⟨x,cx,ex⟩:=ia ka
    obtain ⟨y,cy,ey⟩:=ib kb
    exact ⟨x+y,cx.plus cy, by rw [mul_add]; exact O.toSubring.add_mem ex ey⟩

theorem resultT1 (s : Scaled O e (symbolW0q h r)) (z : ∀ i, readW0q h r (q i) = 0)
    (p : Plan) (v : Term55) (check : inspectPlan q p v = true) : e^8*readW0q h r v∈O := by
  have ok := (Bool.and_eq_true_iff.mp check).1
  obtain ⟨x,c,ex⟩ := soundT1 h r q s z p (plus_ok ok).1
  have eq := zero_spec (c.plus (runCode_spec h r v).neg) (basis_ne h r) check
  rw [← sub_eq_add_neg,sub_eq_zero] at eq
  rwa [←eq]

end PackT
end QSR.Integration.Ord.AxisField.Lower
