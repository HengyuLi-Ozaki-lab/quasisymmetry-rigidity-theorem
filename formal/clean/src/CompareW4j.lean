import EliminateW4j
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

theorem Quiet.pair (p : Quiet O M r t 1 (x+y)) (c : Clock O M r)
    (mx : x∈M) (my : y∈M)
    (rx : Tiny134 O t (hop r 3 x)) (ry : Tiny134 O t (hop r 1 y)) :
    Tiny134 O t x ∧ Tiny134 O t y := by
  have hy := (p.shift c 1).tiny c (show (1:ℤ) ≤ 3 by decide) (by
    rw [hop_add,hop_add,hop_comm r 3 1 x]
    exact (hop_tiny c _ (hop_mem c _ mx) rx).add (hop_tiny c _ (hop_mem c _ my) ry))
  have hx := (p.shift c 3).tiny c (le_refl 1) (by
    rw [hop_add,hop_add,hop_comm r 1 3 y]
    exact (hop_tiny c _ (hop_mem c _ mx) rx).add (hop_tiny c _ (hop_mem c _ my) ry))
  rw [hop_add] at hy hx
  constructor
  · apply Tiny134.unit138 c.co 2 (by decide)
    rw [show ((2:ℤ):K)*x=hop r 1 x+hop r 1 y-hop r 1 y-hop r 3 x by
      unfold hop;push_cast;ring]
    exact (hy.sub ry).sub rx
  · apply Tiny134.unit138 c.co 2 (by decide)
    rw [show ((2:ℤ):K)*y=hop r 1 y-(hop r 3 x+hop r 3 y-hop r 3 x) by
      unfold hop;push_cast;ring]
    exact ry.sub (hx.sub rx)

theorem bounded_self (O : ValuationSubring K) (x : K) : x/x∈O := by
  by_cases e : x=0
  · rw [e,zero_div];exact O.zero_mem
  rw [div_self e];exact O.one_mem

theorem tiny_right (p : Tiny134 O t x) (u : y ∈ O) : Tiny134 O t (x*y) := by
  rw [mul_comm]; exact p.mul u

theorem tiny_only (nt : t≠0) (p : Tiny134 O t (t*x)) : Reduces O x 0 := by
  unfold Tiny134 at p
  rwa [mul_div_cancel_left₀ _ nt] at p

variable {R : Subring K}

theorem Rate.pow (p : Rate R r A E n x) (k : ℕ) :
    Rate R r A E ((k:ℤ)*n) (x^k) := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨R.one_mem,0,Next.zero R A E,by simp [hop]⟩
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul p

theorem Regular.vanish (g : Regular O M r A E Y R)
    (sa : Reduces O A 0) (se : Reduces O E 0)
    (p : Next R A E x) : Reduces O x 0 := by
  obtain ⟨u,mu,v,mv,rfl⟩ := p
  simpa only [zero_mul,zero_add] using
    (sa.mul (Reduces.self (⟨_,g.bounded _ mu⟩ : O))).add
    (se.mul (Reduces.self (⟨_,g.bounded _ mv⟩ : O)))

theorem Regular.signal (g : Regular O M r A E Y R)
    (sa : Reduces O A 0) (se : Reduces O E 0)
    (p : Rate R r A E n x) (ratio : x/t∈O) (ry : y∈R)
    (d : Next R A E (r*δ y)) :
    Tiny134 O t (hop r n (x*y)) := by
  obtain ⟨_,z,hz,eq⟩ := p
  have aux := smallW4a (g.vanish sa se ((hz.mul ry).add d)) ratio
  rw [show hop r n (x*y)=(z*y+r*δ y)*x by
    have h := hop_mul r n 0 x y
    rw [add_zero,eq,show hop r 0 y=r*δ y by simp [hop]] at h
    rw [h]
    ring]
  exact aux

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

