import DrivenW4o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4o
open Drift4d Spectrum4j
open Face4m (raw Fil Marks enough outside localTag permitted before afterMap)
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}

open Face4m (mark)

def Improved (R : Subring K) (A d : K) (τ : ℕ → K) (S : ℕ → Form65) : Prop :=
  ∀ j, (localTag j).2.2=true →
    Fil R A d ((localTag j).1+1) ((localTag j).2.1+1) ((speeds j).eval τ-(S j).eval τ)

theorem propagate {S : ℕ → Form65} (h : Marks R A d τ localTag) (imp : Improved R A d τ S)
    (q : Form65) (ok : (mark localTag q).2.2=true) :
    Fil R A d ((mark localTag q).1+1) ((mark localTag q).2.1+1)
      ((diff131 speeds q).eval τ-(diff131 S q).eval τ) := by
  induction q with
  | lit n =>
    change Fil _ _ _ _ _ (((0:ℤ):K)-((0:ℤ):K))
    rw [sub_self]
    exact Fil.zero _ _ _ _ _
  | atom j => exact imp j ok
  | add x y a c =>
    change ((mark localTag x).2.2 && (mark localTag y).2.2)=true at ok
    obtain ⟨p,b₀⟩ := Bool.and_eq_true_iff.mp ok
    let m := mark localTag x
    let n := mark localTag y
    change Fil _ _ _ (min m.1 n.1+1) (min m.2.1 n.2.1+1)
      (((diff131 speeds x).eval τ+(diff131 speeds y).eval τ)-
       ((diff131 S x).eval τ+(diff131 S y).eval τ))
    rw [add_sub_add_comm]
    exact ((a p).down h.ma h.dd (Nat.succ_le_succ (min_le_left _ _))
      (Nat.succ_le_succ (min_le_left _ _))).add
      ((c b₀).down h.ma h.dd (Nat.succ_le_succ (min_le_right _ _))
        (Nat.succ_le_succ (min_le_right _ _)))
  | mul x y a c =>
    change ((mark localTag x).2.2 && (mark localTag y).2.2)=true at ok
    obtain ⟨p,b₀⟩ := Bool.and_eq_true_iff.mp ok
    let m := mark localTag x
    let n := mark localTag y
    change Fil _ _ _ (m.1+n.1+1) (m.2.1+n.2.1+1)
      (((diff131 speeds x).eval τ*y.eval τ+x.eval τ*(diff131 speeds y).eval τ)-
       ((diff131 S x).eval τ*y.eval τ+x.eval τ*(diff131 S y).eval τ))
    rw [add_sub_add_comm,←sub_mul,←mul_sub]
    apply Fil.add
    · have u := (a p).product (h.weights y b₀)
      rw [Nat.add_right_comm _ 1 _,Nat.add_right_comm _ 1 _] at u
      exact u
    · exact (h.weights x p).product (c b₀)

theorem dropTerms {S : ℕ → Form65} (h : Marks R A d τ localTag) (imp : Improved R A d τ S)
    (q : Form65) (ok : enough localTag 2 2 q=true) :
    Fil R A d 3 3 ((diff131 speeds q).eval τ-(diff131 S q).eval τ) := by
  obtain ⟨p,b₀⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp b₀
  exact (propagate h imp q p).down h.ma h.dd (Nat.succ_le_succ (of_decide_eq_true u))
    (Nat.succ_le_succ (of_decide_eq_true v))

theorem readDelta {f g k : Form65} (h : Marks R A d τ localTag) (sq : τ 0^2 = -1)
    (chk : exact133 (sub (sub f g) k)=true) (ok : enough localTag i j k=true) :
    Fil R A d i j (f.eval τ-g.eval τ) := by
  have e₀ := exact_spec133 sq _ chk
  rw [read_sub,read_sub] at e₀
  rw [sub_eq_zero.mp e₀]
  exact h.check k ok

end Face4o
end QSR.Integration.Ord.AxisField.Lower
