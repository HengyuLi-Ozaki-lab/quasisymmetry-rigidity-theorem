import Data135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000
variable {O : ValuationSubring K} {σ : ℕ → K} {t y z s : K}

theorem rewrite135 {g a z₀ x r : K} (ny : y ≠ 0) (gt : g=t*y) (zy : y^2*z₀=z)
    {h m b i j k e : ℕ} (balance : h+b=e+2*j+m)
    (hx : y^m*x = g^(b+k)*a^(i+k)*z₀^(j+k)*r) :
    y^h*x = t^b*y^e*z^j*a^i*(g*a*z₀)^k*r := by
  apply mul_right_cancel₀ (pow_ne_zero m ny)
  rw [mul_assoc, mul_comm x, hx, ← zy, gt]
  simp only [mul_pow, pow_add, ← pow_mul]
  have hy : y^h*y^b=y^e*y^(2*j)*y^m := by rw [← pow_add,← pow_add,← pow_add,balance]
  calc
    _ = y^h*y^b*(t^b*(t^k*y^k)*a^i*a^k*z₀^j*z₀^k*r) := by ring
    _ = _ := by rw [hy];ring

theorem van135 (c : Side135 O σ t y z s) {b e j i k n : ℕ} {r : K}
    (hr : r ∈ O) (le : n ≤ b) (pos : n < b ∨ 0 < e ∨ 0 < j ∨ 0 < i ∨ 0 < k) :
    Tiny134 O (t^n) (t^b*y^e*z^j*σ 9^i*(σ 1*σ 9*σ 13)^k*r) := by
  have q := (((((c.st.pow (b-n)).mul (c.sy.pow e)).mul (c.sz.pow j)).mul
    (c.sa.pow i)).mul (c.sj.pow k)).mul (Reduces.self (⟨_,hr⟩ : O))
  have zero : (0:ResidueField O)^(b-n)*0^e*0^j*0^i*0^k=0 := by
    rcases pos with h|h|h|h|h
    · rw [zero_pow (Nat.sub_ne_zero_of_lt h)];simp
    · rw [zero_pow h.ne'];simp
    · rw [zero_pow h.ne'];simp
    · rw [zero_pow h.ne'];simp
    · rw [zero_pow h.ne'];simp
  rw [zero,zero_mul,pow_sub₀ _ c.nt le] at q
  unfold Tiny134
  convert q using 1
  ring

theorem vanS135 (c : Side135 O σ t y z s) {b e j i k n : ℕ} {r : K}
    (hr : r ∈ O) (le : n ≤ b) (one : 1 ≤ e+j) (pos : n < b ∨ 1 < e+j ∨ 0 < i ∨ 0 < k) :
    Tiny134 O (t^n*s) (t^b*y^e*z^j*σ 9^i*(σ 1*σ 9*σ 13)^k*r) := by
  cases e with
  | succ e =>
    have q := (van135 c (n:=n) (e:=e) (j:=j) (i:=i) (k:=k) hr le (by omega)).mul c.iy
    unfold Tiny134 at *
    rw [pow_succ]
    convert q using 1
    ring
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      have q := (van135 c (n:=n) (e:=0) (j:=j) (i:=i) (k:=k) hr le (by omega)).mul c.iz
      unfold Tiny134 at *
      rw [pow_succ]
      convert q using 1
      ring

end QSR.Integration.Ord.AxisField.Lower
