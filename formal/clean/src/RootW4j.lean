import QuietW4j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 160000000
set_option maxRecDepth 74000
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

variable {R : Subring K}

/-- Two generated ideal, on the ring of measured elements. -/
def Next (R : Subring K) (A E x : K) : Prop :=
  ∃ a ∈ R, ∃ b ∈ R, x=A*a+E*b

theorem Next.zero (R : Subring K) (A E : K) : Next R A E 0 :=
  ⟨0,R.zero_mem,0,R.zero_mem,by ring⟩

theorem Next.add (a : Next R A E x) (b : Next R A E y) : Next R A E (x+y) := by
  obtain ⟨u,mu,v,mv,rfl⟩ := a
  obtain ⟨w,mw,z,mz,rfl⟩ := b
  exact ⟨_,R.add_mem mu mw,_,R.add_mem mv mz,by ring⟩

theorem Next.mul (a : Next R A E x) (b : y ∈ R) : Next R A E (x*y) := by
  obtain ⟨u,mu,v,mv,rfl⟩ := a
  exact ⟨_,R.mul_mem mu b,_,R.mul_mem mv b,by ring⟩

def Rate (R : Subring K) (r A E : K) (n : ℤ) (x : K) : Prop :=
  x∈R ∧ ∃ z, Next R A E z ∧ hop r n x=x*z

theorem Rate.mul (a : Rate R r A E n x) (b : Rate R r A E m y) :
    Rate R r A E (n+m) (x*y) := by
  obtain ⟨ma,u,hu,du⟩ := a
  obtain ⟨mb,v,hv,dv⟩ := b
  exact ⟨R.mul_mem ma mb,_,hu.add hv,by rw [hop_mul,du,dv];ring⟩

/-- Finite sums of generalized nonpositive modes modulo the next order.
No uniqueness of representatives is needed. -/
inductive Layer (R : Subring K) (r A E : K) : K → Prop
| next {x} (rx : x∈R) (defect : Next R A E x) : Layer R r A E x
| back {x} (rx : x∈R) {n : ℤ} (le : n ≤ 0) (step : Layer R r A E (hop r n x)) :
    Layer R r A E x
| add {x y} (a : Layer R r A E x) (b : Layer R r A E y) :
    Layer R r A E (x+y)

theorem Layer.mem (a : Layer R r A E x) : x∈R := by
  induction a with
  | next h _ => exact h
  | back h _ _ _ => exact h
  | add _ _ i j => exact R.add_mem i j

theorem Layer.entry (rx : x∈R) (le : n ≤ 0) (defect : Next R A E (hop r n x))
    (ra : A∈R) (re : E∈R) : Layer R r A E x := by
  apply Layer.back rx le
  apply Layer.next _ defect
  obtain ⟨a,u,b,v,h⟩ := defect
  rw [h];exact R.add_mem (R.mul_mem ra u) (R.mul_mem re v)

theorem Layer.mul (a : Layer R r A E x) (b : Layer R r A E y) :
    Layer R r A E (x*y) := by
  induction a generalizing y with
  | next h d => exact .next (R.mul_mem h b.mem) (d.mul b.mem)
  | @back x rx n le dx ih =>
    induction b with
    | next h e => rw [mul_comm];exact .next (R.mul_mem h rx) (e.mul rx)
    | @back y ry m l e j =>
      apply Layer.back (R.mul_mem rx ry) (show n+m ≤ 0 by omega)
      rw [hop_mul]
      exact (ih (.back ry l e)).add j
    | add _ _ i j =>
      rw [mul_add]
      exact i.add j
  | add _ _ i j =>
    rw [add_mul]
    exact (i b).add (j b)

structure Regular (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r A E Y : K) (R : Subring K) : Prop where
  bounded : ∀ x ∈ R, x∈O
  inside : ∀ x ∈ R, x∈M
  layers : ∀ x ∈ R, Layer R r A E x
  ra : Rate R r A E 0 A
  re : Rate R r A E 1 E
  ry : Rate R r A E (-1) Y

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

