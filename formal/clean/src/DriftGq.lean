import BoundGq

noncomputable section
namespace QSR.Integration.LiveSx.Rings
open QSR.Target QSR.LocalJet
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ} (g : Rings m r C)
def w (m : Mark Ω B Ψ) (r : Remaining) : m.interval → ℝ :=
  fun s => m.a*(m.params r).S s
include g

theorem sub_rate {x y : m.interval → ℝ} (hx : x∈g.A) (hy : y∈g.A) :
    (m.params r).D (x-y)=(m.params r).D x-(m.params r).D y := by
  have e := g.add (g.A.sub_mem hx hy) hy
  rw [sub_add_cancel] at e
  exact (eq_sub_iff_add_eq.mpr e.symm)

theorem rate_nat (n : ℕ) : (m.params r).D (kp m r (n:ℤ)) =
    kp m r n * (fun _ => (n:ℝ)/2) * w m r := by
  induction n with
  | zero =>
     rw [Nat.cast_zero,kp_zero,show (m.params r).D 1=0 from g.dc 1]
     ext; simp
  | succ n ih =>
    rw [Nat.cast_succ,kp_add,kp_one,g.mul (g.kp_mem _) g.kA,ih,g.dk]
    ext s
    simp only [Pi.mul_apply,Pi.add_apply,Pi.div_apply,Pi.ofNat_apply,Nat.cast_succ,w]
    ring
theorem rate (d : ℤ) : (m.params r).D (kp m r d)=
    kp m r d * (fun _ => (d:ℝ)/2) * w m r := by
  by_cases hd : 0≤d
  · rw [show d=(d.toNat:ℤ) by omega,rate_nat g]
    simp only [Int.cast_natCast]
  rw [show d= -((-d).toNat:ℤ) by omega]
  generalize (-d).toNat=n
  have e := g.mul (g.kp_mem (n:ℤ)) (g.kp_mem (-(n:ℤ)))
  rw [kp_opp,show (m.params r).D 1=0 from g.dc 1,g.rate_nat] at e
  ext s
  have u := congrFun e s
  simp only [Pi.mul_apply,Pi.add_apply,Pi.zero_apply] at u
  simp only [Pi.mul_apply,Int.cast_neg,Int.cast_natCast]
  apply mul_left_cancel₀ (show kp m r (n:ℤ) s≠0 from zpow_ne_zero _ (m.k_pos r s).ne')
  linear_combination -u

omit g in
theorem Bound.rate {g : Rings m r C} {d : ℤ} {x : m.interval → ℝ}
    (hx : g.Bound d x) : g.Bound d ((m.params r).D x) := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [g.mul (g.kp_mem _) (g.sub hy),g.rate]
  refine ⟨(fun _ => (d:ℝ)/2) * w m r*y + (m.params r).D y,?_,by ring⟩
  exact g.R.add_mem (g.R.mul_mem (g.R.mul_mem (g.const _) g.wR) hy) (g.dR hy)

end QSR.Integration.LiveSx.Rings
