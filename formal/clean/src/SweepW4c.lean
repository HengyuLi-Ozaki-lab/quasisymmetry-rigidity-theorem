import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

noncomputable def sh (r : K) (n : ℕ) (x : K) := r*δ x+(n:K)*x

theorem sh_add (r : K) (n : ℕ) (x y : K) :
    sh r n (x+y) = sh r n x + sh r n y := by
  unfold sh
  rw [map_add]
  ring

theorem sh_mul (r : K) (n k : ℕ) (x y : K) :
    sh r (n+k) (x*y) = sh r n x*y+x*sh r k y := by
  unfold sh
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_add]
  ring

theorem sh_comm (r : K) (n k : ℕ) (x : K) :
    sh r n (sh r k x) = sh r k (sh r n x) := by
  unfold sh
  simp only [map_add,Derivation.leibniz,Derivation.map_natCast,smul_eq_mul]
  ring

inductive Sweep (r : K) (B : K → Prop) : K → Prop
| endpt {x} (b : B x) : Sweep r B x
| step {x} (n : ℕ) (b : Sweep r B (sh r n x)) : Sweep r B x

variable {r x y : K} {B : K → Prop}

theorem Sweep.shift (p : Sweep r B x) (stable : ∀ n z, B z → B (sh r n z))
    (n : ℕ) : Sweep r B (sh r n x) := by
  induction p with
  | endpt a => exact .endpt (stable _ _ a)
  | step k _ ih => exact .step k (by rw [sh_comm];exact ih)

theorem Sweep.plus (p : Sweep r B x) (q : Sweep r B y)
    (stable : ∀ n z, B z → B (sh r n z))
    (sum : ∀ w z, B w → B z → B (w+z)) : Sweep r B (x+y) := by
  induction p generalizing y with
  | @endpt x a =>
    induction q generalizing x with
    | endpt b => exact .endpt (sum _ _ a b)
    | step n _ ih =>
      apply Sweep.step n
      rw [sh_add]
      exact ih (stable n _ a)
  | step n _ ih =>
    apply Sweep.step n
    rw [sh_add]
    exact ih (q.shift stable n)

structure Clock (O : ValuationSubring K) (M : IntermediateField ℂ K) (r : K) : Prop where
  co : ConstantsIn O
  mr : r ∈ M
  closed : ∀ x ∈ M, δ x ∈ M
  log : ∀ x ∈ M, r*δ x/x ∈ O
  small : ∀ x ∈ M, ∀ s, Tiny134 O s x → Tiny134 O s (r*δ x)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {s t : K}

theorem Clock.sh_mem (c : Clock O M r) (n : ℕ) (b : x ∈ M) : sh r n x ∈ M :=
  add_mem (mul_mem c.mr (c.closed _ b)) (mul_mem (natCast_mem _ n) b)

theorem Clock.ord (c : Clock O M r) (mx : x ∈ M) (e : x/s ∈ O) :
    r*δ x/s ∈ O := by
  by_cases ne : x=0
  · rw [ne,map_zero,mul_zero,zero_div]
    exact O.zero_mem
  have z := O.mul_mem _ _ (c.log _ mx) e
  rwa [div_mul_div_cancel₀ ne] at z

theorem Clock.sh_ord (c : Clock O M r) (n : ℕ) (mx : x ∈ M) (e : x/s ∈ O) :
    sh r n x/s ∈ O := by
  rw [sh,add_div,mul_div_assoc (n:K)]
  exact O.add_mem _ _ (c.ord mx e) (O.mul_mem _ _ (natCast_mem O.toSubring n) e)

theorem Sweep.remove (p : Sweep r B x) (c : Clock O M r)
    {j : ℕ} (nj : 0 < j) (mode : ModeW4b O r j s)
    (ms : s ∈ M) (mx : x ∈ M)
    (terminal : ∀ z w, B z → z ∈ M → w ∈ M → w ∈ O → Reduces O (r*δ w) 0 →
      Tiny134 O s (z-s*w) → Reduces O w 0)
    (my : y ∈ M) (oy : y ∈ O) (dy : Reduces O (r*δ y) 0)
    (eq : Tiny134 O s (x-s*y)) : Reduces O y 0 := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  induction p generalizing y with
  | endpt e => exact terminal _ _ e mx my oy dy eq
  | @step x n _ ih =>
    have q := c.small _ (sub_mem mx (mul_mem ms my)) s eq
    have k : Reduces O ((j:K)+n) ((j:ResidueField O)+n) := by
      simpa only [Int.cast_natCast] using (coef136 c.co (j:ℤ)).add (coef136 c.co (n:ℤ))
    have ne : (j:ResidueField O)+n ≠ 0 := by
      rw [←Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (by omega)
    have yt := Reduces.self (⟨_,oy⟩ : O)
    have w := mode.1
    rw [Int.cast_natCast] at w
    have a := (w.sub (show Reduces O (j:K) (j:ResidueField O) from
      by simpa only [Int.cast_natCast] using coef136 c.co (j:ℤ))).mul yt
    rw [sub_self,zero_mul] at a
    have e : Tiny134 O s (sh r n x-s*(((j:K)+n)*y)) := by
      have b := eq.num (n:ℤ)
      unfold Tiny134 at *
      rw [Int.cast_natCast] at b
      convert ((q.add b).add a).add dy using 1
      · change _ = _ + (r*δ s/s-(j:K))*y + _
        rw [sh,map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
        field_simp [mode.2]
        ring
      · ring
    have my' := mul_mem (add_mem (natCast_mem M j) (natCast_mem M n)) my
    have dy' : Reduces O (r*δ (((j:K)+n)*y)) 0 := by
      rw [Derivation.leibniz,map_add,Derivation.map_natCast,Derivation.map_natCast,
        zero_add,smul_zero,add_zero,smul_eq_mul,mul_left_comm]
      simpa only [mul_zero] using k.mul dy
    have gone := ih (c.sh_mem n mx) my' (O.mul_mem _ _ (as_member k) oy) dy' e
    have out := (k.mul yt).unique gone
    have rz := (mul_eq_zero.mp out).resolve_left ne
    rw [rz] at yt
    exact yt

end Transport4c
end QSR.Integration.Ord.AxisField.Lower

