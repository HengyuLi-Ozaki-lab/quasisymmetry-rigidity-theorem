import Pivot58
import Finite57
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (p : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))

structure FourData (v t i a b : ResidueField O) : Prop where
  size : Sized56 O ((δ (k h))⁻¹) c.e 1 (symbol55 h r) 4 5
  dk : Reduces O ((δ (k h))⁻¹*δ (k h)) 1
  k2 : Reduces O (seed58 h c 2 (k h)) 0
  k3 : Reduces O (seed58 h c 3 (k h)) i
  k4 : Reduces O (seed58 h c 4 (k h)) a
  j2 : Reduces O (seed58 h c 2 (j h)) v
  j3 : Reduces O (seed58 h c 3 (j h)) t
  j4 : Reduces O (seed58 h c 4 (j h)) b

theorem jet_one (n : ℕ) (x : K) : scaledJet h c.e 1 n x = seed58 h c n x := by
  simp only [scaledJet,seed58,one_pow,mul_one]

theorem measured_four (f : Fiber δ (k h) (j h)) (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (q : FastCenter h f O) (d : JerkChart O ((c.e:K)^2*fastT h))
    {I A B' : ResidueField O}
    (hi : Reduces O (scaledJet h c.e d.w 3 (k h)) I)
    (ha : Reduces O (scaledJet h c.e d.w 4 (k h)) A)
    (hb : Reduces O (scaledJet h c.e d.w 4 (j h)) B') :
    FourData h r c (residue O c.V) (residue O d.T) I A B' := by
  let s : FirstCenter h O := ⟨q.base,q.nonzero,q.curv,q.shear,q.small,q.rate⟩
  have e := (finite_center_data h r f c d rows mf q).1
  have size := fourth_sized h r s c d hi ha hb
  obtain ⟨dk,u,v,t⟩ := first_rates h s c d
  rw [measured_fast_zero h r f mf q c] at u
  rw [e] at size
  rw [e] at hi ha hb u v t
  simp only [show ((1:O):K) = (1:K) from rfl,jet_one] at hi ha hb u v t
  exact ⟨size,dk,u,hi,ha,v,t,hb⟩

variable {v t i a b X Y : ResidueField O}
theorem fifth_sized (g : FourData h r c v t i a b)
    (hx : Reduces O (seed58 h c 5 (k h)) X)
    (hy : Reduces O (seed58 h c 5 (j h)) Y) :
    Sized56 O ((δ (k h))⁻¹) c.e 1 (symbol55 h r) 5 6 := by
  intro n ii ci
  by_cases k5 : n = 21
  · subst n
    change ((δ (k h))⁻¹)^5*(c.e:K)^4*(1:K)^2*δ^[5] (k h) ∈ O
    rw [one_pow,mul_one]
    exact as_member hx
  by_cases j5 : n = 27
  · subst n
    change ((δ (k h))⁻¹)^5*(c.e:K)^4*(1:K)^2*δ^[5] (j h) ∈ O
    rw [one_pow,mul_one]
    exact as_member hy
  have eq : order56 5 n = order56 4 n ∧ order56 4 n ≤ 5 := by
    unfold order56 at *
    split_ifs at * <;> omega
  unfold extra56 level56
  rw [eq.1]
  exact g.size n ii eq.2

include p in
theorem bounded_tail {n : ℕ} (size : Sized56 O ((δ (k h))⁻¹) c.e 1 (symbol55 h r) (n-1) n)
    (x : Term55) (test : small56 (n-1) n (n-1) 7 (runCode x) = true) :
    Reduces O (((δ (k h))⁻¹)^(n+1) * (c.e:K)^(n-1) * read55 h r x) 0 := by
  have u : Reduces O (Pack.basis (symbol55 h r)) (1*putConstant p.base (m.a:ℂ)) :=
    p.curv.mul (p.base.specialize (m.a:ℂ))
  have nz : 1*putConstant p.base (m.a:ℂ) ≠ 0 :=
    mul_ne_zero one_ne_zero ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have out := check_small p.base p.small size u nz (runCode_spec h r x) test
  simpa only [show ((1:O):K) = (1:K) from rfl,one_pow,mul_one] using out

end QSR.Integration.Ord.AxisField.Fast
