import FinalW0f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {O : ValuationSubring K} {t d x y : K} {a b c u v w : ℂ} {X Y : ResidueField O}
variable {n m : ℕ}

structure Gauge0g (O : ValuationSubring K) (t d : K) where
  co : ConstantsIn O
  nt : t ≠ 0
  nd : d ≠ 0
  st : Reduces O t 0
  sd : Reduces O d 0
  tiny : Reduces O (t^3/d) 0

def Jet0g (g : Gauge0g O t d) (n : ℕ) (x : K) (a b c : ℂ) (X : ResidueField O) : Prop :=
  Reduces O ((x*t^n - (algebraMap ℂ K a + algebraMap ℂ K b*t + algebraMap ℂ K c*t^2))/d) X

variable {g : Gauge0g O t d}
theorem Jet0g.lead (p : Jet0g g n x a b c X) : Reduces O (x*t^n) (putConstant g.co a) := by
  unfold Jet0g at p
  have q := (p.mul g.sd).add (((g.co.specialize a).add
    ((g.co.specialize b).mul g.st)).add ((g.co.specialize c).mul (g.st.pow 2)))
  rwa [div_mul_cancel₀ _ g.nd,sub_add_cancel,mul_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero,add_zero,zero_add] at q

theorem Jet0g.zero {r : ResidueField O} (p : Jet0g g n x a b c X) (hx : x = 0)
    (rd : Reduces O (d/t^2) r) : putConstant g.co c + X*r = 0 ∧ (r=0 → X=0) := by
  subst x
  have ea := p.lead
  rw [zero_mul] at ea
  have za := (map_eq_zero (putConstant g.co)).mp (ea.unique (Reduces.zero O))
  unfold Jet0g at p
  rw [za,map_zero,zero_mul,zero_add,zero_sub] at p
  have eb := ((p.mul rd).mul g.st).add ((g.co.specialize c).mul g.st)
  rw [mul_zero,mul_zero,zero_add] at eb
  have zb : b = 0 := by
    have ez : Reduces O (-algebraMap ℂ K b) 0 := by
      convert eb using 1
      field_simp [g.nt,g.nd]
      ring
    exact (map_eq_zero (putConstant g.co)).mp (neg_eq_zero.mp ((g.co.specialize b).neg.unique ez))
  rw [zb,map_zero,zero_mul,zero_add] at p
  have e := (g.co.specialize c).add (p.mul rd)
  rw [show algebraMap ℂ K c + -(algebraMap ℂ K c*t^2)/d*(d/t^2) = 0 by
    field_simp [g.nt,g.nd];ring] at e
  have lim := e.unique (Reduces.zero O)
  refine ⟨lim,fun z => ?_⟩
  rw [z,mul_zero,add_zero] at lim
  rw [(map_eq_zero (putConstant g.co)).mp lim,map_zero,zero_mul,neg_zero,zero_div] at p
  exact p.unique (Reduces.zero O)

theorem Jet0g.cst (g : Gauge0g O t d) (a : ℂ) : Jet0g g 0 (algebraMap ℂ K a) a 0 0 0 := by
  unfold Jet0g
  simp only [pow_zero,mul_one,map_zero,zero_mul,add_zero,sub_self,zero_div]
  exact Reduces.zero O

theorem Jet0g.nat (g : Gauge0g O t d) (i : ℕ) : Jet0g g 0 (i:K) i 0 0 0 := by
  simpa only [map_natCast] using Jet0g.cst g (i:ℂ)

theorem Jet0g.add (p : Jet0g g n x a b c X) (q : Jet0g g n y u v w Y) :
    Jet0g g n (x+y) (a+u) (b+v) (c+w) (X+Y) := by
  unfold Jet0g at *
  convert p.add q using 1
  simp only [map_add]
  ring

theorem Jet0g.neg (p : Jet0g g n x a b c X) : Jet0g g n (-x) (-a) (-b) (-c) (-X) := by
  unfold Jet0g at *
  convert p.neg using 1
  simp only [map_neg]
  ring

theorem Jet0g.sub (p : Jet0g g n x a b c X) (q : Jet0g g n y u v w Y) :
    Jet0g g n (x-y) (a-u) (b-v) (c-w) (X-Y) := by
  simp only [sub_eq_add_neg]
  exact p.add q.neg

theorem Jet0g.mul (p : Jet0g g n x a b c X) (q : Jet0g g m y u v w Y) :
    Jet0g g (n+m) (x*y) (a*u) (a*v+b*u) (a*w+b*v+c*u)
      (X*putConstant g.co u+putConstant g.co a*Y) := by
  have rq := q.lead
  have rp := ((g.co.specialize a).add ((g.co.specialize b).mul g.st)).add
    ((g.co.specialize c).mul (g.st.pow 2))
  have err := (((g.co.specialize b).mul (g.co.specialize w)).add
    ((g.co.specialize c).mul (g.co.specialize v))).add
    (((g.co.specialize c).mul (g.co.specialize w)).mul g.st)
  unfold Jet0g at *
  have e := ((p.mul rq).add (rp.mul q)).add (err.mul g.tiny)
  simp only [mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at e
  convert e using 1
  simp only [map_add,map_mul,pow_add]
  ring

theorem Jet0g.sq (p : Jet0g g n x a b c X) :
    Jet0g g (n+n) (x^2) (a^2) (2*a*b) (2*a*c+b^2) (2*putConstant g.co a*X) := by
  rw [_root_.sq x]
  convert p.mul p using 1 <;> ring

theorem Jet0g.cube (p : Jet0g g n x a b c X) :
    Jet0g g (n+n+n) (x^3) (a^3) (3*a^2*b) (3*a^2*c+3*a*b^2) (3*(putConstant g.co a)^2*X) := by
  rw [pow_succ x]
  convert p.sq.mul p using 1 <;> (try simp only [map_pow]) <;> ring

theorem Jet0g.four (p : Jet0g g n x a b c X) :
    Jet0g g (n+n+n+n) (x^4) (a^4) (4*a^3*b) (4*a^3*c+6*a^2*b^2) (4*(putConstant g.co a)^3*X) := by
  rw [pow_succ x]
  convert p.cube.mul p using 1 <;> (try simp only [map_pow]) <;> ring

theorem Jet0g.raise (p : Jet0g g n x a b c X) : Jet0g g (n+1) x 0 a b 0 := by
  unfold Jet0g at *
  have e := (p.mul g.st).add ((g.co.specialize c).mul g.tiny)
  rw [mul_zero,mul_zero,zero_add] at e
  convert e using 1
  rw [map_zero,pow_succ]
  ring

theorem Jet0g.high (g : Gauge0g O t d) (p : Reduces O (x*t^n) X) (lt : n+3 ≤ m) :
    Jet0g g m x 0 0 0 0 := by
  unfold Jet0g
  have e := (p.mul g.tiny).mul (g.st.pow (m-(n+3)))
  rw [mul_zero,zero_mul] at e
  convert e using 1
  simp only [map_zero,zero_mul,add_zero,sub_zero]
  rw [show t^m = (t^n*t^3)*t^(m-(n+3)) by rw [←pow_add,←pow_add,Nat.add_sub_of_le lt]]
  ring

end QSR.Integration.Ord.AxisField.Lower
