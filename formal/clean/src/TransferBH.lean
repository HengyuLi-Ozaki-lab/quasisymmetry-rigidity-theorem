import RemainderBH
import SourceBH
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


variable {v u : ℕ → K} {x y z w s : K} {d : ℕ}
theorem Matched.lower (a : Matched O θ (ρ^9) x y)
    (n : ρ≠0) (i : ρ∈O) (l : d≤9) : Matched O θ (ρ^d) x y := by
  have e : ρ^9=ρ^(9-d)*ρ^d := by rw [←pow_add,Nat.sub_add_cancel l]
  have q := a.diff
  have t := a.ref
  rw [e,mul_left_comm] at q
  rw [e] at t
  exact ⟨q.drop (O.pow_mem i _) (pow_ne_zero _ n),t.drop (O.pow_mem i _) (pow_ne_zero _ n)⟩

theorem Matched.down (a : Matched O θ s (z*x) (w*y)) (h : Common O θ (z/s) (w/s)) :
    Matched O θ 1 x y := by
  apply h.strip
  constructor
  · unfold Tiny134
    rw [mul_one,div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,div_div,mul_comm s θ]
    exact a.diff
  · unfold Tiny134
    rw [div_one,div_mul_eq_mul_div]
    exact a.ref

theorem mixed (a : Near O θ x y) (b : Near O θ z w) (c : Reduces O x 0) (e : Reduces O w 0) :
    Matched O θ 1 (x*z) (y*w) := by
  constructor
  · have i : Tiny134 O 1 x := by rwa [Tiny134,div_one]
    have j : Tiny134 O 1 w := by rwa [Tiny134,div_one]
    have m := i.mul b.diff
    have n := j.mul a.diff
    unfold Tiny134 at *
    rw [div_one,div_mul_eq_mul_div,mul_comm _ x] at m
    rw [div_one,div_mul_eq_mul_div] at n
    rw [mul_one,show x*z-y*w=x*(z-w)+(x-y)*w by ring,add_div]
    simpa only [add_zero] using m.add n
  · unfold Tiny134
    rw [div_one]
    simpa only [mul_zero] using (Reduces.self (⟨_,a.right⟩ : O)).mul e

structure Lens (O : ValuationSubring K) (ρ θ : K) (σ τ v u : ℕ → K) : Prop where
  actual : σ=inflate v
  ref : τ=inflate u
  close : ∀ j, Near O θ (v j) (u j)
  sq : v 0 ^ 2= -1
  sq' : u 0 ^ 2= -1
  units : Common O θ (v 10/ρ) (u 10/ρ)
  leftV : Reduces O (vd.eval v) 0
  rightV : Reduces O (vd.eval u) 0

theorem Lens.bound (a : Lens O ρ θ σ τ v u) (p : Form65) :
    Near O θ (p.eval v) (p.eval u) := by
  induction p with
  | lit z => exact Near.same (intCast_mem O.toSubring z)
  | atom i => exact a.close i
  | mul p q hp hq => exact hp.mul hq
  | add p q hp hq =>
    rw [add_evalHW1j,add_evalHW1j]
    refine ⟨O.toSubring.add_mem hp.left hq.left,O.toSubring.add_mem hp.right hq.right,?_⟩
    rw [add_sub_add_comm,add_div]
    exact O.toSubring.add_mem hp.diff hq.diff

theorem Lens.pull {p : Form65} {t : Triple} {e : Split}
    (a : Lens O ρ θ σ τ v u) (b : Coupled O ρ θ σ τ)
    (h : test p t e d 1=true) (l : d+2≤9)
    (r : Matched O θ (ρ^9) (p.eval σ) (p.eval τ)) :
    Matched O θ 1 (e.product.eval v) (e.product.eval u) := by
  obtain ⟨j,c,f⟩ := decompose h
  have z := b.high j
  rw [subHW1j_eval,subHW1j_eval] at z
  have t0 := z.push (r.lower b.close.nr (as_member b.close.sr) l)
  rw [a.actual,a.ref,f _ a.sq,f _ a.sq'] at t0
  have w := a.units.pow (d+2)
  rw [div_pow,div_pow] at w
  have t1 := t0.down w
  have sc : Matched O θ 1 (v 10) (u 10) := by
    have m := (show Matched O θ 1 ρ ρ from
      ⟨by rw [sub_self];exact Tiny134.zero140 _ _,by rw [Tiny134,div_one]; exact b.close.sr⟩).mul a.units.near
    rwa [div_mul_cancel₀ _ b.close.nr,div_mul_cancel₀ _ b.close.nr] at m
  have atc := sc.mul (a.bound c)
  rw [mul_comm _ (v 10),mul_comm _ (u 10)] at atc
  exact t1.pop atc

structure Centered (O : ValuationSubring K) (u : ℕ → K) : Prop where
  p : Reduces O (pd.eval u) 0
  z : Reduces O (zd.eval u) 0
  y : Reduces O (yd.eval u) 0

theorem Lens.extract {e : Split}
    (a : Lens O ρ θ σ τ v u) (b : Centered O u)
    (r : Matched O θ 1 (e.product.eval v) (e.product.eval u))
    (i : Common O θ (e.M.eval v) (e.M.eval u)) :
    Matched O θ 1 (e.N.eval v) (e.N.eval u) := by
  let k := Form65.add (.mul vd e.A)
      (.add (.mul pd e.P) (.add (.mul zd e.Z) (.mul yd e.Y)))
  have q (p f : Form65) (t : Reduces O (p.eval u) 0) :
      Reduces O ((Form65.mul p f).eval u) 0 := by
    rw [mul_evalHW1j]
    simpa only [zero_mul] using t.mul (Reduces.self (⟨_,(a.bound f).right⟩ : O))
  have ek : Reduces O (k.eval u) 0 := by
    simpa only [add_zero] using (q vd e.A a.rightV).add
      ((q pd e.P b.p).add ((q zd e.Z b.z).add (q yd e.Y b.y)))
  change Matched _ _ _ (e.M.eval v*e.N.eval v+vd.eval v*k.eval v)
    (e.M.eval u*e.N.eval u+vd.eval u*k.eval u) at r
  exact i.strip (r.pop (mixed (a.bound vd) (a.bound k) a.leftV ek))

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
