import Split13

/-! Align two monomial denominators by their integer gcds. Valid for
all Good fractions, independently of a normalization convention. -/
namespace QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse

def common (a b : Mon) : Mon :=
  ⟨a.key.gcd b.key,a.coeff.gcd b.coeff⟩

def remove (a d : Mon) : Mon := ⟨a.key/d.key,a.coeff/d.coeff⟩

theorem factor_left (a b : Mon) :
    combine (remove a (common a b)) (common a b) = a := by
  cases a
  simp only [combine,remove,common,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem factor_right (a b : Mon) :
    combine (remove b (common a b)) (common a b) = b := by
  cases b
  simp only [combine,remove,common,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

def align (a b : Frac) : Frac :=
  let d := common a.den b.den
  let l := remove a.den d
  let r := remove b.den d
  ⟨plus (bump r a.num) (bump l b.num),combine r a.den⟩

def minus (a b : Frac) : Frac := align a (neg b)

variable {e : Env} {x y : ℝ} {a b : Frac}

theorem Good.align (p : Good e x a) (q : Good e y b) :
    Good e (x+y) (Sparse.align a b) := by
  have al := congrArg (weight e) (factor_left a.den b.den)
  have ar := congrArg (weight e) (factor_right a.den b.den)
  rw [weight_combine] at al ar
  refine ⟨?_,?_⟩
  · simp only [Sparse.align,weight_combine]
    exact mul_ne_zero (left_ne_zero_of_mul (ar.symm ▸ q.1)) p.1
  · simp only [Sparse.align,ev_plus,ev_bump,p.2,q.2,weight_combine]
    rw [← al,← ar]
    ring

theorem Good.minus (p : Good e x a) (q : Good e y b) :
    Good e (x-y) (Sparse.minus a b) := by
  rw [sub_eq_add_neg]
  exact p.align q.neg

theorem sound_lcm (h : e.val 4 = e.val 21 - e.val 9 - e.val 25)
    (p : Good e x a) (q : Good e y b) (n : ℕ)
    (test : reduce4 n (minus a b).num = []) : x = y := by
  have r := p.minus q
  have z := r.2
  rw [← eval_reduce4 e h n,test,ev] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right r.1)

end QSR.Integration.Ord.Lead.Perm.Body.Four.Sparse
