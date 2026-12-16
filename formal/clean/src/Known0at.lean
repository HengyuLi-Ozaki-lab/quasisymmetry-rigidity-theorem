import Packets0at
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Scale0at
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Normal0as
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
variable {s : K} {σ : ℕ→K}

variable {I : IntermediateField ℂ K} {D : Derivation ℂ K K}
variable {j : ℕ} {z x y : K} {q a b : ResidueField O}

def Known (I : IntermediateField ℂ K) (O : ValuationSubring K) (D : Derivation ℂ K K)
    (j : ℕ) (z x : K) : Prop := ∃ a b, Marked I O D j z x a b

theorem Known.mul (px : Known I O D j z x) (py : Known I O D j z y)
    (p : Probe I O s D j z q) : Known I O D j z (x*y) := by
  obtain ⟨_,_,u⟩ := px
  obtain ⟨_,_,v⟩ := py
  exact ⟨_,_,u.mul v p⟩

theorem Known.sub (px : Known I O D j z x) (py : Known I O D j z y) :
    Known I O D j z (x-y) := by
  obtain ⟨_,_,u⟩ := px
  obtain ⟨_,_,v⟩ := py
  exact ⟨_,_,u.sub v⟩

theorem Known.euler (px : Known I O D j z x)
    (p : Probe I O s D j z q) : Known I O D j z (s*D x) := by
  obtain ⟨_,_,u⟩ := px
  exact ⟨_,_,u.euler p⟩

theorem known (p : Probe I O s D j z q) (g : ∀ n, Known I O D j z (σ n))
    {u : Term55} (ok : isRing u=true) : Known I O D j z (pval σ u) := by
  induction u with
  | atom i => exact g i
  | lit i => exact ⟨_,_,p.num i⟩
  | add _ _ h k =>
    obtain ⟨_,_,u⟩ := h (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨_,_,v⟩ := k (Bool.and_eq_true_iff.mp ok).2
    exact ⟨_,_,u.add v⟩
  | sub _ _ h k =>
    exact (h (Bool.and_eq_true_iff.mp ok).1).sub (k (Bool.and_eq_true_iff.mp ok).2)
  | mul _ _ h k =>
    exact (h (Bool.and_eq_true_iff.mp ok).1).mul (k (Bool.and_eq_true_iff.mp ok).2) p
  | neg _ h =>
    obtain ⟨_,_,u⟩ := h ok
    exact ⟨_,_,u.neg⟩
  | pow _ n h =>
    obtain ⟨_,_,u⟩ := h ok
    exact ⟨_,_,u.pow p n⟩
  | inv | der | div => exact False.elim (Bool.false_ne_true ok)

theorem vanish (p : Probe I O s D j z q) (g : ∀ n, Known I O D j z (σ n))
    (u : Marked I O D j z (σ 0) 0 0) {v : Term55} (ok : isRing v=true) :
    Marked I O D j z (pval σ (.mul (.atom 0) v)) 0 0 := by
  obtain ⟨a,b,t⟩ := known p g ok
  have h := u.mul t p
  simp only [zero_mul,zero_add] at h
  exact h

theorem join {x y : Term55} (u : Marked I O D j z (pval σ x) 0 0)
    (v : Marked I O D j z (pval σ y) 0 0) :
    Marked I O D j z (pval σ (.add x y)) 0 0 := by
  have h := u.add v
  rw [zero_add] at h
  exact h

theorem anchor (p : Probe I O s D j z q)
    (σ : ℕ→K) : Marked I O D j z (pval σ (.lit 0)) 0 0 := by
  simpa only [Nat.cast_zero] using p.num 0

theorem attach (σ : ℕ→K) (x y : Parts) :
    pval σ (assemble (x++y))=pval σ (assemble x)+pval σ (assemble y) := by
  induction x with
  | nil =>
    change pval σ (assemble y)=(↑(0:ℕ):K)+pval σ (assemble y)
    rw [Nat.cast_zero,zero_add]
  | cons i t ih =>
    change pval σ i.2+pval σ (assemble (t++y))=pval σ i.2+pval σ (assemble t)+pval σ (assemble y)
    rw [ih,add_assoc]

theorem pick (p : Probe I O s D j z q) {x y : Parts}
    (u : Marked I O D j z (pval σ (assemble x)) a b)
    (v : Marked I O D j z (pval σ (assemble y)) 0 0)
    (e : pval σ (assemble (x++y))=0) : b=0 := by
  have h := u.add v
  rw [attach] at e
  rw [e] at h; simp only [add_zero] at h
  exact h.unique p.zero

end QSR.Integration.Ord.AxisField.Lower.Scale0at
