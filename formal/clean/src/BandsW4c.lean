import SweepW4c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

inductive Band (O : ValuationSubring K) (M : IntermediateField ℂ K) (r E : K) : K → Prop
| term {x} (n : ℕ) (mx : x ∈ M) (ox : x ∈ O) (err : sh r n x/E ∈ O) : Band O M r E x
| plus {x y} (a : Band O M r E x) (b : Band O M r E y) : Band O M r E (x+y)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r E u x y s : K}

theorem Band.mem (a : Band O M r E x) : x ∈ M ∧ x ∈ O := by
  induction a with
  | term _ mx ox _ => exact ⟨mx,ox⟩
  | plus _ _ ih jh => exact ⟨add_mem ih.1 jh.1,O.add_mem _ _ ih.2 jh.2⟩

theorem Band.mul (a : Band O M r E x) (b : Band O M r E y) : Band O M r E (x*y) := by
  induction a with
  | plus _ _ ih jh => rw [add_mul];exact ih.plus jh
  | @term x n mx ox ex =>
    induction b with
    | plus _ _ ih jh => rw [mul_add];exact ih.plus jh
    | @term y k my oy ey =>
      apply Band.term (n+k) (mul_mem mx my) (O.mul_mem _ _ ox oy)
      rw [sh_mul,add_div,mul_div_right_comm,mul_div_assoc x]
      exact O.add_mem _ _ (O.mul_mem _ _ ex oy) (O.mul_mem _ _ ox ey)

theorem Band.num (n : ℤ) : Band O M r E (n:K) := by
  apply Band.term 0 (intCast_mem M _) (intCast_mem O.toSubring _)
  rw [sh,Derivation.map_intCast,mul_zero,Nat.cast_zero,zero_mul,zero_add,zero_div]
  exact O.zero_mem

theorem Band.one : Band O M r E 1 := by
  simpa only [Int.cast_one] using (Band.num (O:=O) (M:=M) (r:=r) (E:=E) 1)

theorem Band.pow (a : Band O M r E x) (n : ℕ) : Band O M r E (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact Band.one
  | succ _ ih => rw [pow_succ];exact ih.mul a

theorem Band.tiny (c : Clock O M r) (oe : E ∈ O) (ne : E ≠ 0) (mx : x ∈ M)
    (e : x/E ∈ O) : Band O M r E x := by
  have ox := O.mul_mem _ _ e oe
  rw [div_mul_cancel₀ _ ne] at ox
  exact .term 0 mx ox (c.sh_ord 0 mx e)

theorem Band.deriv (a : Band O M r E x) (c : Clock O M r) (oe : E ∈ O)
    (ne : E ≠ 0) : Band O M r E (r*δ x) := by
  induction a with
  | @term x n mx ox ex =>
    have w := (Band.tiny c oe ne (c.sh_mem n mx) ex).plus
      ((Band.num (-(n:ℤ))).mul (Band.term n mx ox ex))
    rw [sh,Int.cast_neg,Int.cast_natCast,neg_mul,add_neg_cancel_right] at w
    exact w
  | plus _ _ ih jh =>
    rw [map_add,mul_add]
    exact ih.plus jh

noncomputable def Bound (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r E u x : K) : Prop := ∃ n : ℕ, Band O M r E (x*u^n)

theorem Band.bound (a : Band O M r E x) : Bound O M r E u x :=
  ⟨0,by rw [pow_zero,mul_one];exact a⟩

theorem Bound.inv (nu : u ≠ 0) : Bound O M r E u u⁻¹ :=
  ⟨1,by rw [pow_one,inv_mul_cancel₀ nu];exact Band.one⟩

theorem Bound.mul (a : Bound O M r E u x) (b : Bound O M r E u y) :
    Bound O M r E u (x*y) := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨k,hk⟩ := b
  exact ⟨n+k,by rw [pow_add,mul_mul_mul_comm];exact hn.mul hk⟩

theorem Bound.add (a : Bound O M r E u x) (b : Bound O M r E u y)
    (bu : Band O M r E u) : Bound O M r E u (x+y) := by
  obtain ⟨n,hn⟩ := a
  obtain ⟨k,hk⟩ := b
  refine ⟨n+k,?_⟩
  rw [add_mul,pow_add,← mul_assoc,mul_comm (u^n) (u^k),← mul_assoc]
  exact (hn.mul (bu.pow k)).plus (hk.mul (bu.pow n))

theorem Bound.deriv (a : Bound O M r E u x) (c : Clock O M r) (oe : E ∈ O)
    (ne : E ≠ 0) (bu : Band O M r E u) (nu : u ≠ 0) :
    Bound O M r E u (r*δ x) := by
  obtain ⟨n,h⟩ := a
  have b := (h.deriv c oe ne).bound (u:=u)
  have v := (bu.pow n).deriv c oe ne
  have k : Bound O M r E u (u^n)⁻¹ :=
    ⟨n,by rw [inv_mul_cancel₀ (pow_ne_zero _ nu)];exact .one⟩
  have l := b.add ((((Band.num (-1)).mul h).mul v).bound.mul k) bu
  convert l.mul k using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Int.cast_neg,Int.cast_one]
  field_simp [nu]
  ring

end Transport4c
end QSR.Integration.Ord.AxisField.Lower

