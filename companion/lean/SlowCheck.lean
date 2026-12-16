import Mathlib.Tactic

/- An integer certificate for a family of polynomials in H,Y,J.
   The binary split only brings equal exponents together. Soundness
   uses the two complementary filters and needs no exponent bound. -/
namespace QSRPaper.Slow

abbrev Exp := ℕ × ℕ × ℕ
abbrev Term := Exp × ℤ
abbrev Poly := List Term

def term (h y j : ℕ) (n : ℤ) : Term := ((h,y,j),n)

def times (a b : Term) : Term :=
  term (a.1.1+b.1.1) (a.1.2.1+b.1.2.1) (a.1.2.2+b.1.2.2) (a.2*b.2)

def prod (f g : Poly) : Poly := f.flatMap fun a => g.map (times a)

def key (t : Term) : ℕ := (t.1.1*12+t.1.2.1)*12+t.1.2.2

def le (a b : Term) : Bool := decide (key a ≤ key b)

def scan : Poly → Exp → ℤ → Bool
  | [], _, c => c == 0
  | t::l, m, c =>
    if m == t.1 then scan l m (c+t.2)
    else (c == 0) && scan l t.1 t.2

/-- The splitting tree is an efficiency device. Each leaf must pass
    the full equality test on the exponent triples. -/
def part (n : ℕ) (t : Term) : Bool := (key t / (2^n)) % 2 == 0

def check : ℕ → Poly → Bool
  | 0, l => scan l (0,0,0) 0
  | n+1, l => check n (l.filter (part n)) && check n (l.filter fun t => !(part n t))

def cert (p : Poly) (z : ℤ) : Bool :=
  check 11 (term 0 0 0 (-z) :: p)

section
variable {F : Type*} [Field F] (H Y J : F)

def powAt (m : Exp) := H^m.1 * Y^m.2.1 * J^m.2.2
def value (s : Term) := (s.2 : F) * powAt H Y J s.1
def eval (l : Poly) := (l.map (value H Y J)).sum

lemma eval_append (l r : Poly) : eval H Y J (l++r) = eval H Y J l + eval H Y J r := by
  simp [eval]

lemma eval_times (t : Term) (l : Poly) :
    eval H Y J (l.map (times t)) = value H Y J t * eval H Y J l := by
  induction l with
  | nil => simp [eval]
  | cons x l ih =>
    change value H Y J (times t x) + eval H Y J (l.map (times t)) =
      value H Y J t * (value H Y J x + eval H Y J l)
    rw [ih, mul_add]
    congr 1
    simp only [value, times, term, powAt, Int.cast_mul, pow_add]
    ring

lemma eval_prod (l r : Poly) :
    eval H Y J (prod l r) = eval H Y J l * eval H Y J r := by
  induction l with
  | nil => simp [prod, eval]
  | cons t l ih =>
    change eval H Y J (r.map (times t) ++ prod l r) =
      (value H Y J t + eval H Y J l) * eval H Y J r
    rw [eval_append, eval_times, ih, add_mul]

lemma scan_sound (l : Poly) (m : Exp) (c : ℤ) (h : scan l m c = true) :
    (c : F) * powAt H Y J m + eval H Y J l = 0 := by
  induction l generalizing m c with
  | nil =>
    simp only [scan, beq_iff_eq] at h
    simp [h, eval]
  | cons t l ih =>
    change (c : F) * powAt H Y J m + (value H Y J t + eval H Y J l) = 0
    rw [scan] at h
    split at h
    · next hm =>
        have hm' : m = t.1 := beq_iff_eq.mp hm
        subst m
        have he := ih t.1 (c+t.2) h
        rwa [Int.cast_add, add_mul, add_assoc] at he
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Int.cast_zero, zero_mul, zero_add]
      exact ih _ _ h.2

lemma eval_split (p : Poly) (f : Term → Bool) :
    eval H Y J p = eval H Y J (p.filter f) + eval H Y J (p.filter fun t => !(f t)) := by
  induction p with
  | nil => simp [eval]
  | cons t l ih =>
    cases e : f t <;>
      simp [eval, List.filter_cons, e] at ih ⊢ <;> rw [ih] <;> abel

lemma check_sound (p : Poly) (n : ℕ) (ok : check n p = true) :
    eval H Y J p = 0 := by
  induction n generalizing p with
  | zero =>
    have h := scan_sound H Y J p (0,0,0) 0 ok
    simpa using h
  | succ n ih =>
    rw [check, Bool.and_eq_true] at ok
    rw [eval_split H Y J p (part n), ih _ ok.1, ih _ ok.2, add_zero]

theorem cert_sound (p : Poly) (z : ℤ) (h : cert p z = true) :
    eval H Y J p = (z : F) := by
  have e := check_sound H Y J (term 0 0 0 (-z) :: p) 11 h
  change value H Y J (term 0 0 0 (-z)) + eval H Y J p = 0 at e
  symm
  simpa [value, term, powAt, neg_add_eq_zero] using e

def combination (A B C D a b c d : Poly) :=
  prod a A ++ prod b B ++ prod c C ++ prod d D

theorem exclude [CharZero F] (A B C D a b c d : Poly) (z : ℤ) (nz : z ≠ 0)
    (ok : cert (combination A B C D a b c d) z = true)
    (ha : eval H Y J A = 0) (hb : eval H Y J B = 0)
    (hc : eval H Y J C = 0) (hd : eval H Y J D = 0) : False := by
  have e := cert_sound H Y J _ _ ok
  simp only [combination, eval_append, eval_prod, ha, hb, hc, hd, mul_zero, add_zero] at e
  exact Int.cast_ne_zero.mpr nz e.symm
end
end QSRPaper.Slow
#print axioms QSRPaper.Slow.cert_sound
#print axioms QSRPaper.Slow.exclude
