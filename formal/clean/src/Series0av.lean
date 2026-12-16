import SmallT1
import Rules0av
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Taylor0av
open IsLocalRing Fast Normal0as
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
variable {F : Type} [_root_.Field F] [Algebra ℂ F]
variable {I : IntermediateField ℂ F} {O : ValuationSubring F} {D : Derivation ℂ F F}
variable {s x y z : F} {a b c : ℕ→ResidueField O}

open PackT
variable {E : Type} [_root_.Field E] {σ : ℕ→F} {σ' : ℕ→ℕ→ResidueField O}

noncomputable def series (m : ℕ→ℕ→E) : Term55 → ℕ→E :=
  @Term55.rec (fun _ => ℕ→E) m (fun n => sc (n:E))
    (fun _ _ a b => a+b) (fun _ _ => prod) (fun _ a => -a)
    (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ a b => a-b) (fun _ _ _ _ => 0) (fun _ n a => power a n)

noncomputable def val (m : ℕ→E) : Term55 → E :=
  @Term55.rec (fun _ => E) m (fun n => (n:E))
    (fun _ _ a b => a+b) (fun _ _ a b => a*b) (fun _ a => -a)
    (fun _ a => a⁻¹) (fun _ _ => 0)
    (fun _ _ a b => a-b) (fun _ _ a b => a/b) (fun _ n a => a^n)

theorem series_jet (co : ConstantsIn O) (h : ∀ i,Jet O D (σ i) (σ' i))
    (t : Term55) (ok : isRing t=true) : Jet O D (val σ t) (series σ' t) := by
  induction t with
  | atom i => exact h i
  | lit n => exact natural co n
  | add _ _ x y =>
    exact (x (Bool.and_eq_true_iff.mp ok).1).add (y (Bool.and_eq_true_iff.mp ok).2)
  | mul _ _ x y =>
    exact (x (Bool.and_eq_true_iff.mp ok).1).mul (y (Bool.and_eq_true_iff.mp ok).2)
  | neg _ x => exact (x ok).neg
  | sub _ _ x y =>
    exact (x (Bool.and_eq_true_iff.mp ok).1).sub (y (Bool.and_eq_true_iff.mp ok).2)
  | pow _ n x => exact (x ok).pow co n
  | inv | der | div => exact False.elim (Bool.false_ne_true ok)

noncomputable def advance (v : ℕ→E) (c : ℕ) (a : ℕ→E) : ℕ→E :=
  prod v (eul a-prod (sc (c:E)) a)

noncomputable def track (v : ℕ→E) (c : ℕ) (a : ℕ→E) : ℕ→ℕ→E :=
  @Nat.rec (fun _ => ℕ→E) a (fun n d => advance v (n+c) d)

end QSR.Integration.Ord.AxisField.Lower.Taylor0av
