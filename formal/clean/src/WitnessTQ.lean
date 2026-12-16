import ClockTQ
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {χ t : ℂ} {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

open CommonTF (term term_spec coeff frame_x)
open FastGe
variable {E x y : K} {v w a b k0 c : ResidueField O}

abbrev Issue (h : Ready u m) (O : ValuationSubring K) (E : K) (N : ℕ) (z : K)
    (d : ResidueField O) := Probe (intrinsic h) O E (deriv E) N z d
abbrev AtomAt (_p : Issue h O E j z d) (x : K) (v b : ResidueField O) :=
  Marked (intrinsic h) O (deriv E) j z x v b

theorem panel (p : Issue h O E j z d) : Panel h O E d := by
  refine ⟨p.co,p.ts,?_,p.ms⟩
  intro h
  have k := p.ds
  rw [h,map_zero] at k
  exact zero_ne_one k

def Witness (p : Issue h O E j z d) (σ : ℕ → ResidueField O) (x : K) (a : FastGe.Dual) : Prop :=
  ∃ v k, AtomAt p x v k ∧ Correct σ v a.val ∧ Correct σ k a.rate

variable {p : Issue h O E j z d} {σ : ℕ → ResidueField O} {l m₁ : FastGe.Dual}

theorem Witness.terms (nz : basis σ≠0) (t u : Term55)
    (g : AtomAt p x (term σ t) (term σ u)) :
    Witness p σ x (FastGe.Dual.ofTerms t u) := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  exact ⟨_,_,g,term_spec σ nz t,term_spec σ nz u⟩

theorem Witness.natural (p : Issue h O E j z d) (σ : ℕ → ResidueField O) (n : ℕ) :
    Witness p σ n (.lit n) := by
  exact ⟨n,0,p.num n,Correct.lit σ n,by simpa only [Nat.cast_zero] using Correct.lit σ 0⟩

theorem Witness.neg (u : Witness p σ x l) : Witness p σ (-x) l.neg := by
  obtain ⟨_,_,j,e,v⟩ := u
  exact ⟨_,_,j.neg,e.neg,v.neg⟩

theorem Witness.add (u : Witness p σ x l) (v : Witness p σ y m₁) :
    Witness p σ (x+y) (l.add m₁) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.add k,e.plus f,w.plus s⟩

theorem Witness.mul (u : Witness p σ x l) (v : Witness p σ y m₁) :
    Witness p σ (x*y) (l.mul m₁) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.mul k p,e.mul f,(w.mul f).plus (e.mul s)⟩

theorem Witness.pow (u : Witness p σ x l) (n : ℕ) :
    Witness p σ (x^n) (l.power n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (show Witness p σ 1 (.lit 1) by simpa only [Nat.cast_one] using natural p σ 1)
  | succ j ih => rw [pow_succ']; exact u.mul ih

theorem Witness.eval (pt : ℕ → K) (inp : ℕ → FastGe.Dual)
    (ok : ∀ j, Witness p σ (pt j) (inp j)) (q : Expr68) :
    Witness p σ (q.read pt) (FastGe.Dual.expand inp q) := by
  induction q with
  | atom i => exact ok i
  | lit n => exact natural p σ n
  | neg _ ih => exact ih.neg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pow _ n a => exact a.pow n


theorem Witness.infer {b0 : K} {n : ℕ} (nz : basis σ≠0)
    (u : Witness p σ x l) (t : Term55)
    (chk : zeroCheck ((runCode t).plus l.rate.neg)=true)
    (mp : AtomAt p b0 a b) (na : a≠0) (vy : Witness p σ y m₁)
    (hn : 0<n) (eq : b0*x+E^n*y=0) :
    term σ t=0 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  obtain ⟨v,k,w,_,e⟩ := u
  obtain ⟨_,_,g,_,_⟩ := vy
  have f := (mp.mul w p).add ((p.param.pow p n).mul g p)
  rw [eq,zero_pow hn.ne'] at f
  have v0 : v=0 := (mul_eq_zero.mp (by
    simpa only [zero_mul,add_zero] using f.rx.unique p.zero.rx : a*v=0)).resolve_left na
  have k0 : k=0 := (mul_eq_zero.mp (by
    simpa only [v0,zero_mul,mul_zero,add_zero,zero_add] using f.unique p.zero : a*k=0)).resolve_left na
  have h := (term_spec σ nz t).plus e.neg
  rw [k0,neg_zero,add_zero] at h
  exact zero_spec h nz chk

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
