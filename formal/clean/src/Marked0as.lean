import Mixed0as
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Normal0as
open IsLocalRing
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
variable {F : Type} [_root_.Field F] [Algebra ℂ F]
variable {I : IntermediateField ℂ F} {O : ValuationSubring F} {D : Derivation ℂ F F}
variable {s x y z : F} {j : ℕ} {a b c d q : ResidueField O}

theorem iter_zero (D : Derivation ℂ F F) (j : ℕ) : D^[j] 0=0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,map_zero]

theorem Probe.reg (p : Probe I O s D j z q)
    (mx : x∈I) (rx : Reduces O x a) (h : Regular O D x) : Marked I O D j z x a 0 :=
  ⟨mx,fun n _ => h n, rx,p.small (h j)⟩

theorem Regular.const (co : ConstantsIn O) (r : ℂ) :
    Regular O D (algebraMap ℂ F r) := by
  intro n
  cases n with
  | zero => exact co r
  | succ n => rw [Function.iterate_succ_apply,Derivation.map_algebraMap,iter_zero];exact O.zero_mem

theorem Clock.time (p : Clock I O s D) : Regular O D s := by
  intro n
  cases n with
  | zero => obtain ⟨w,rfl,_⟩ := p.ts; exact w.property
  | succ n =>
    rw [Function.iterate_succ_apply,p.ds,← map_one (algebraMap ℂ F)]
    exact Regular.const p.co _ n

theorem Probe.param (p : Probe I O s D j z q) : Marked I O D j z s 0 0 :=
  p.reg p.ms p.ts p.time

theorem Probe.val (p : Probe I O s D j z q) (r : ℂ) :
    Marked I O D j z (algebraMap ℂ F r) (putConstant p.co r) 0 :=
  p.reg (I.algebraMap_mem r) (p.co.specialize r) (Regular.const p.co _)

theorem Probe.num (p : Probe I O s D j z q) (n : ℕ) :
    Marked I O D j z (n:F) (n:ResidueField O) 0 := by
  simpa only [map_natCast] using (p.val n)

theorem Probe.zero (p : Probe I O s D j z q) : Marked I O D j z 0 0 0 := by
  simpa only [map_zero] using p.val 0

theorem Probe.one (p : Probe I O s D j z q) : Marked I O D j z 1 1 0 := by
  simpa only [map_one] using p.val 1

theorem Marked.unique (px : Marked I O D j z x a b) (py : Marked I O D j z x c d) :
    b=d := px.top.unique py.top

theorem Marked.add (px : Marked I O D j z x a b) (py : Marked I O D j z y c d) :
    Marked I O D j z (x+y) (a+c) (b+d) := by
  refine ⟨add_mem px.mx py.mx,?_,px.rx.add py.rx,?_⟩
  · intro n h
    rw [iter_add]
    exact O.add_mem _ _ (px.reg n h) (py.reg n h)
  · rw [iter_add,add_div]
    exact px.top.add py.top

theorem Marked.neg (px : Marked I O D j z x a b) :
    Marked I O D j z (-x) (-a) (-b) := by
  refine ⟨neg_mem px.mx,?_,px.rx.neg,?_⟩
  · intro n h
    rw [iter_neg]
    exact O.toSubring.neg_mem (px.reg n h)
  · rw [iter_neg,neg_div]
    exact px.top.neg

theorem Marked.sub (px : Marked I O D j z x a b) (py : Marked I O D j z y c d) :
    Marked I O D j z (x-y) (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using px.add py.neg

theorem Marked.mul (px : Marked I O D j z x a b) (py : Marked I O D j z y c d)
    (p : Probe I O s D j z q) : Marked I O D j z (x*y) (a*c) (b*c+a*d) := by
  refine ⟨mul_mem px.mx py.mx,px.reg.mul py.reg,px.rx.mul py.rx,?_⟩
  cases j with
  | zero => exact (Nat.lt_irrefl _ p.pos).elim
  | succ j =>
    have r := (p.small (mixed px.reg py.reg)).add
      ((px.top.mul py.rx).add (px.rx.mul py.top))
    rw [zero_add] at r
    convert r using 1
    ring

theorem Marked.pow (px : Marked I O D j z x a b) (p : Probe I O s D j z q) (n : ℕ) :
    Marked I O D j z (x^n) (a^n) (n*a^(n-1)*b) := by
  induction n with
  | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul] using p.one
  | succ n ih =>
    rw [pow_succ,pow_succ]
    have g := ih.mul px p
    convert g using 1
    cases n <;> simp only [Nat.cast_succ,Nat.cast_zero,Nat.add_sub_cancel,pow_succ] <;> ring

end QSR.Integration.Ord.AxisField.Lower.Normal0as
