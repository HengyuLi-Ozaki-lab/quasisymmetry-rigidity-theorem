import NearW0f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
theorem nears0f {w u v z s C κ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : K}
    {β : ℂ}
    (co : ConstantsIn O) (nw : w ≠ 0)
    (rs : Near0f O w s) (rk : Near0f O w κ)
    (rx : Near0f O w (u/w)) (ry : Near0f O w (v/w^2))
    (rz : Near0f O w (z/w^3))
    (rt : Reduces O w⁻¹ 0) (mc : C ∈ O)
    (rc0 : Near0f O w c0)
    (mc1 : c1 ∈ O)
    (mc2 : c2 ∈ O)
    (rc3 : Near0f O w c3)
    (mc4 : c4 ∈ O)
    (rc5 : Near0f O w c5)
    (mc6 : c6 ∈ O)
    (mc7 : c7 ∈ O)
    (rc8 : Near0f O w c8)
    (mc9 : c9 ∈ O) :
    let t := w⁻¹
    let x := u/w
    let y := v/w^2
    let r := z/w^3
    let q := C*t-2*x
    let A := κ*(-x-s+5*y+2*r)
    let B := κ*(5*s+2*(y-s))
    let D := κ*(2*s)
    let e := B*s*q+D*s*(-2*q-2*y)+(c0*x+c1*t+c2*x*t+c3*y+c4*t^2+c5*x^3+c6*x^2*t+c7*x*t^2+c8*r+c9*t^3)
    Near0f O w (A*algebraMap ℂ K β+e) := by
  intro t x y r q A B D e
  have two : Near0f O w (2:K) := by simpa only [map_ofNat] using Near0f.cst co w (2:ℂ)
  have five : Near0f O w (5:K) := by simpa only [map_ofNat] using Near0f.cst co w (5:ℂ)
  have rt' : Near0f O w t := by simpa only [one_mul] using Near0f.t nw rt O.one_mem
  have rq : Near0f O w q := (Near0f.t nw rt mc).sub (two.mul rx)
  have ra : Near0f O w A := rk.mul (((rx.neg.sub rs).add (five.mul ry)).add (two.mul rz))
  have rb : Near0f O w B := rk.mul ((five.mul rs).add (two.mul (ry.sub rs)))
  have rd : Near0f O w D := rk.mul (two.mul rs)
  have r4 : Near0f O w (c4*t^2) := by
    rw [sq,←mul_assoc];exact (Near0f.t nw rt mc4).mul rt'
  have r7 : Near0f O w (c7*x*t^2) := by
    rw [sq,←mul_assoc];exact (Near0f.t nw rt (O.mul_mem _ _ mc7 rx.1)).mul rt'
  have r9 : Near0f O w (c9*t^3) := by
    rw [show t^3=t*t^2 by ring,←mul_assoc];exact (Near0f.t nw rt mc9).mul (rt'.pow 2)
  apply (ra.mul (Near0f.cst co w β)).add
  apply (((rb.mul rs).mul rq).add ((rd.mul rs).mul ((two.neg.mul rq).sub (two.mul ry)))).add
  exact (((((((((rc0.mul rx).add (Near0f.t nw rt mc1)).add
    (Near0f.t nw rt (O.mul_mem _ _ mc2 rx.1))).add (rc3.mul ry)).add r4).add
    (rc5.mul (rx.pow 3))).add (Near0f.t nw rt (O.mul_mem _ _ mc6 (rx.pow 2).1))).add r7).add
    (rc8.mul rz)).add r9

theorem clean_near0f (r : Remaining) (co : ConstantsIn O) {w : K} (mk : Near0f O w (k h))
    (t : Term55) (c : clean0e t = true) : Near0f O w (read55 h r t) := by
  induction t with
  | atom n =>
    change decide (n=0 ∨ (2 ≤ n ∧ n ≤ 16)) = true at c
    rcases of_decide_eq_true c with rfl | ⟨lo,hi⟩
    · exact mk
    interval_cases n <;> exact Near0f.cst co w _
  | lit n => exact Near0f.nat co w n
  | add _ _ a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
    exact (a u).add (b v)
  | mul _ _ a b =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
    exact (a u).mul (b v)
  | neg _ a => exact (a c).neg
  | pow _ n a => exact (a c).pow n
  | _ => exact False.elim (Bool.false_ne_true c)

end QSR.Integration.Ord.AxisField.Lower

