import SetupW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

variable {O : ValuationSubring K} {M : IntermediateField ℂ K}
variable {r A x y z q : K} {k : ℕ} {σ : ℕ → K}

noncomputable def At (O : ValuationSubring K) (A : K) (k : ℕ) (x : K) := x/A^k ∈ O

theorem At.add (h : At O A k x) (g : At O A k y) : At O A k (x+y) := by
  rw [At,add_div]
  exact O.add_mem _ _ h g

theorem At.sub (h : At O A k x) (g : At O A k y) : At O A k (x-y) := by
  rw [At,sub_div]
  exact O.sub_mem h g

theorem At.mul (h : At O A k x) (g : y ∈ O) : At O A k (y*x) := by
  rw [At,mul_div_assoc]
  exact O.mul_mem _ _ g h

theorem At.right (h : At O A k x) (g : y ∈ O) : At O A k (x*y) :=
  mul_comm y x ▸ h.mul g

theorem At.step (h : At O A k x) (g : y/A ∈ O) : At O A (k+1) (y*x) := by
  rw [At,pow_succ',←div_mul_div_comm]
  exact O.mul_mem _ _ g h

theorem At.base (m : ∀ j, σ j ∈ O) (f : Form65) : At O A 0 (f.eval σ) := by
  rw [At,pow_zero,div_one]
  exact member131 m f

theorem At.zero (O : ValuationSubring K) (A : K) (k : ℕ) : At O A k 0 := by
  rw [At,zero_div]
  exact O.zero_mem

structure Marked (O : ValuationSubring K) (A : K) (σ : ℕ → K) : Prop where
  mem : ∀ j, σ j ∈ O
  ax : σ 9/A ∈ O
  xx : σ 12/A ∈ O
  zz : σ 14/A ∈ O
  pp : σ 15/A ∈ O

theorem At.four (h : Marked O A σ) {a b c d : Form65}
    (p : At O A k (a.eval σ)) (l : At O A k (b.eval σ))
    (m : At O A k (c.eval σ)) (n : At O A k (d.eval σ)) :
    At O A (k+1) ((Face4h.four a b c d).eval σ) :=
  (p.step h.ax).add ((l.step h.xx).add ((m.step h.zz).add (n.step h.pp)))

theorem At.parts (h : Bound140 O σ (σ 9)) {a b c d : Form65}
    (p : At O (σ 9) k (a.eval σ)) (l : At O (σ 9) k (b.eval σ))
    (m : At O (σ 9) k (c.eval σ)) (n : At O (σ 9) k (d.eval σ)) :
    At O (σ 9) (k+1) ((Drift4d.parts a b c d).eval σ) :=
  (p.step h.ha).add ((l.step h.hx).add ((m.step h.hv).add (n.step h.hb)))

theorem At.chain (h : At O A k x) (e : x-y=z) (a : At O A k z) : At O A k y := by
  rw [←e] at a
  have v := h.sub a
  rwa [sub_sub_cancel] at v

theorem At.congr (h : At O A k (x-y)) (e : y=z) : At O A k (x-z) := by rwa [←e]

theorem At.rate (h : At O A k x) (c : Transport4c.Clock O M r) (m : x ∈ M) :
    At O A k (Drift4d.D r x) := c.ord m h

theorem approximate {T : ℕ → Form65}
    (mem : ∀ j, σ j ∈ O) (law : ∀ i, i < 16 → At O A k (q*Drift4d.D r (σ i)-(T i).eval σ))
    (f : Form65) (ok : good131 f = true) :
    At O A k (q*Drift4d.D r (f.eval σ) - (diff131 T f).eval σ) := by
  induction f with
  | lit n =>
    change At _ _ _ (q*Drift4d.D r (n:K)-((0:ℤ):K))
    rw [Derivation.map_intCast,mul_zero,Int.cast_zero,sub_zero]
    exact At.zero _ _ _
  | atom i =>
    change decide (i < 16) = true at ok
    exact law i (of_decide_eq_true ok)
  | add x y hx hy =>
    change (good131 x && good131 y)=true at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    change At _ _ _ (q*Drift4d.D r (x.eval σ+y.eval σ)-((diff131 T x).eval σ+(diff131 T y).eval σ))
    convert (hx a).add (hy b) using 1
    rw [map_add]
    ring
  | mul x y hx hy =>
    change (good131 x && good131 y)=true at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    change At _ _ _ (q*Drift4d.D r (x.eval σ*y.eval σ)-
      ((diff131 T x).eval σ*y.eval σ+x.eval σ*(diff131 T y).eval σ))
    convert ((hx a).right (member131 mem y)).add ((hy b).mul (member131 mem x)) using 1
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring

end Face4h
end QSR.Integration.Ord.AxisField.Lower

