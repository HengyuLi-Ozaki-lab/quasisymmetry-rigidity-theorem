import JetTF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y : K} {d v w a b : ResidueField O}


open FastGe

noncomputable def term {F : Type} [Field F] (σ : ℕ → F) : Term55 → F :=
  @Term55.rec (fun _ => F) σ (fun n => (n:F))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ _ => 0) (fun _ _ a b => a-b)
    (fun _ _ a b => a/b) (fun _ n a => a^n)

theorem term_spec {F : Type} [Field F] [CharZero F] (σ : ℕ → F) (nz : basis σ≠0) (x : Term55) :
    Correct σ (term σ x) (runCode x) := by
  induction x with
  | atom i => exact Correct.atom _ i
  | lit n => exact Correct.lit _ n
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b
  | neg _ h => exact h.neg
  | inv _ h => exact h.inverse nz
  | der _ _ => intro f; contradiction
  | sub x y a b =>
    change Correct _ (term σ x - term σ y) _
    rw [sub_eq_add_neg]
    exact a.plus b.neg
  | div x y a b =>
    change Correct _ (term σ x / term σ y) _
    rw [div_eq_mul_inv]
    exact a.mul (b.inverse nz)
  | pow x n a => exact a.power n

def Tracks (p : Frame h O E s ρ d) (σ : ℕ → ResidueField O) (x : K) (a : FastGe.Dual) : Prop :=
  ∃ v k, Jet p x v k ∧ Correct σ v a.val ∧ Correct σ k a.rate

variable {p : Frame h O E s ρ d} {σ : ℕ → ResidueField O} {l m₁ : FastGe.Dual}

theorem Tracks.terms (nz : basis σ≠0) (t u : Term55)
    (g : Jet p x (term σ t) (term σ u)) :
    Tracks p σ x (FastGe.Dual.ofTerms t u) := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  exact ⟨_,_,g,term_spec σ nz t,term_spec σ nz u⟩

theorem Tracks.natural (p : Frame h O E s ρ d) (σ : ℕ → ResidueField O) (n : ℕ) :
    Tracks p σ n (.lit n) := by
  exact ⟨n,0,p.lit n,Correct.lit σ n,by simpa only [Nat.cast_zero] using Correct.lit σ 0⟩

theorem Tracks.neg (u : Tracks p σ x l) : Tracks p σ (-x) l.neg := by
  obtain ⟨_,_,j,e,v⟩ := u
  exact ⟨_,_,j.neg,e.neg,v.neg⟩

theorem Tracks.add (u : Tracks p σ x l) (v : Tracks p σ y m₁) :
    Tracks p σ (x+y) (l.add m₁) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.add k,e.plus f,w.plus s⟩

theorem Tracks.mul (u : Tracks p σ x l) (v : Tracks p σ y m₁) :
    Tracks p σ (x*y) (l.mul m₁) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.mul k,e.mul f,(w.mul f).plus (e.mul s)⟩

theorem Tracks.pow (u : Tracks p σ x l) (n : ℕ) :
    Tracks p σ (x^n) (l.power n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (show Tracks p σ 1 (.lit 1) by simpa only [Nat.cast_one] using natural p σ 1)
  | succ j ih => rw [pow_succ']; exact u.mul ih

theorem Tracks.eval (pt : ℕ → K) (inp : ℕ → FastGe.Dual)
    (ok : ∀ j, Tracks p σ (pt j) (inp j)) (q : Expr68) :
    Tracks p σ (q.read pt) (FastGe.Dual.expand inp q) := by
  induction q with
  | atom i => exact ok i
  | lit n => exact natural p σ n
  | neg _ ih => exact ih.neg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pow _ n a => exact a.pow n

theorem Tracks.infer (nz : basis σ≠0)
    (u : Tracks p σ x l) (eq : x=0) (t : Term55)
    (chk : zeroCheck ((runCode t).plus l.rate.neg)=true) :
    term σ t=0 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  obtain ⟨_,_,j,_,z⟩ := u
  have h := (term_spec σ nz t).plus z.neg
  rw [j.zero_rate eq,neg_zero,add_zero] at h
  exact zero_spec h nz chk

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
