import Rep2iK
noncomputable section
namespace QSR.Integration.RankI
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2200000000
set_option maxRecDepth 300000

variable {F : Type} [Field F] {p t m h : F}

noncomputable def evalG (p t m h : F) : G → F :=
  @List.rec _ (fun _ => F) 0 (fun a _ r =>
    (a.2.2.2.2:F)*m^a.1*h^a.2.1*t^a.2.2.1*p^a.2.2.2.1+r)

noncomputable def poly (p : F) : List ℤ → F :=
  @List.rec ℤ (fun _ => F) 0 (fun n _ q => (n:F)+p*q)

noncomputable def evalU (p t m h : F) : U → F :=
  @List.rec _ (fun _ => F) 0 (fun a _ r =>
    poly p a.2.2.2*m^a.1*h^a.2.1*t^a.2.2.1+r)

theorem lifted (ops : Ops p) (ns : List ℤ) :
    Lift p (cost ns) (pack ns) (poly p ns) := by
  induction ns with
  | nil =>
    have q := ops.lit 0
    rw [Int.cast_zero] at q
    exact q
  | cons n ns ih =>
    have t := ops.mul ops.indet ih
    rw [one_mul] at t
    exact ops.add (ops.lit n) t

theorem powIndet (ops : Ops p) (i : ℕ) : Lift p 1 (radix^i) (p^i) := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero]
    have q := ops.lit 1
    rw [Int.cast_one] at q
    exact q
  | succ i ih =>
    rw [pow_succ,pow_succ]
    exact ops.mul ih ops.indet

theorem gRep (ops : Ops p) (t m h : F) (a : G) :
    Rep p t m h (grow a) (evalG p t m h a) := by
  induction a with
  | nil => exact .nil
  | cons u s ih =>
    obtain ⟨i,j,k,d,c⟩ := u
    have l := ops.mul (ops.lit c) (powIndet ops d)
    rw [mul_one] at l
    change Rep p t m h (.node i j k c.natAbs (c*radix^d) (grow s))
      ((c:F)*m^i*h^j*t^k*p^d+evalG p t m h s)
    convert Rep.node (i:=i) (j:=j) (k:=k) l ih using 1
    ring

theorem uRep (ops : Ops p) (t m h : F) (a : U) :
    Rep p t m h (urow a) (evalU p t m h a) := by
  induction a with
  | nil => exact .nil
  | cons u s ih =>
    obtain ⟨i,j,k,q⟩ := u
    exact Rep.node (i:=i) (j:=j) (k:=k) (lifted ops q) ih

theorem sound (ops : Ops p) (t m h : F)
    {g₀ g₁ g₂ g₃ : G} {u₀ u₁ u₂ u₃ : U} {q : List ℤ}
    (cert : certify g₀ g₁ g₂ g₃ u₀ u₁ u₂ u₃ q = true)
    (a : evalG p t m h g₀=0) (b : evalG p t m h g₁=0)
    (c : evalG p t m h g₂=0) (d : evalG p t m h g₃=0) :
    pack q≠0 ∧ t^2*(t+(p+2)^2)*poly p q=0 := by
  have prod (g : G) (u : U) := Rep.mul ops (gRep ops t m h g) (uRep ops t m h u)
  have r := Rep.plus ops (Rep.plus ops
      (Rep.plus ops (prod g₀ u₀) (prod g₁ u₁))
      (Rep.plus ops (prod g₂ u₂) (prod g₃ u₃))) (prod goalG (goalU q))
  unfold certify at cert
  obtain ⟨ok,n⟩ := Bool.and_eq_true_iff.mp cert
  have fin := Rep.cancel ops r ok
  rw [a,b,c,d] at fin
  have v : evalG p t m h goalG = -(t^2*(t+(p+2)^2)) := by
    change ((-4:ℤ):F)*m^0*h^0*t^2*p^0+(((-4:ℤ):F)*m^0*h^0*t^2*p^1+
      (((-1:ℤ):F)*m^0*h^0*t^2*p^2+(((-1:ℤ):F)*m^0*h^0*t^3*p^0+0)))=_
    push_cast
    ring
  have u : evalU p t m h (goalU q) = poly p q := by
    change poly p q*m^0*h^0*t^0+0=_
    ring
  rw [v,u] at fin
  exact ⟨by simpa using n,by linear_combination -fin⟩

end QSR.Integration.RankI

