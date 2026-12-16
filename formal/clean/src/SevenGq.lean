import TopGq
import FrameGq
noncomputable section
namespace QSR.Integration.LiveSx.Rings
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
variable {Ω : Set V} {B : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {r : Remaining} {C : ℝ} {g : Rings m r C} {σ : ℕ → ℝ}

noncomputable def topTest (q : Frame) :=
  decide (q.lo<q.hi) && uniform q.base q.hi && uniform q.tilt q.hi

theorem Hold.head {q : Frame} (a : g.Hold σ 0 q) (v : topTest q=true) :
    Fits m r C σ 0 q.base ∧ Fits m r C σ 0 q.tilt := by
  simp only [topTest,Bool.and_eq_true,decide_eq_true_eq] at v
  have h := a.2.neg
  rw [zero_sub,neg_neg] at h
  obtain ⟨u,w⟩ := g.split_linear h (mono_point v.1.2) (mono_point v.2) v.1.1
  have e := Frame.checked a.1
  have f : Fits m r C σ (point m r C σ q.base) q.base := Fits.from_verify e.2.1.1
  have l : Fits m r C σ (point m r C σ q.tilt) q.tilt := Fits.from_verify e.2.2.1
  rw [u] at f
  rw [w] at l
  exact ⟨f,l⟩

theorem Fits.zeroMul {p q : Data} {x : m.interval → ℝ} (a : Fits m r C σ 0 p)
    (b : Fits m r C σ x q) : Fits m r C σ 0 (p.mul q) := by
  simpa only [zero_mul] using a.mul b
theorem Fits.zeroAdd {p q : Data} (a : Fits m r C σ 0 p)
    (b : Fits m r C σ 0 q) : Fits m r C σ 0 (p.plus q) := by
  simpa only [zero_add] using a.add b
theorem Fits.zeroSub {p q : Data} (a : Fits m r C σ 0 p)
    (b : Fits m r C σ 0 q) : Fits m r C σ 0 (p.plus q.neg) := by
  simpa only [sub_zero] using a.sub b

noncomputable def balance (u v x y z f l : Data) : Data :=
  let a := Data.atom 2
  let b := Data.atom 4
  let k := Data.atom 0
  let add := ((f.mul a).mul (.lit 40)).plus ((l.mul b).mul (.lit 240))
  let neg := (((((u.mul a).mul (.lit 45)).plus ((v.mul b).mul (.lit 15))).plus
    ((x.mul a).mul (.lit 24))).plus ((y.mul b).mul (.lit 8))).plus
    ((z.mul (b.power 2)).mul (.lit 24))
  let sum := add.plus ((((neg.mul a).mul b).mul (k.power 2)).neg)
  sum.plus (((((a.power 2).mul (b.power 2)).mul (k.power 4)).mul (.lit 40)).neg)

theorem no_balance {u v x y z f l : Data} (sb : σ 4=m.b)
    (h : Fits m r C σ 0 u) (i : Fits m r C σ 0 v) (j : Fits m r C σ 0 x)
    (q : Fits m r C σ 0 y) (w : Fits m r C σ 0 z) (a : Fits m r C σ 0 f)
    (b : Fits m r C σ 0 l) (e : zeroCheck (balance u v x y z f l)=true) : False := by
  have p := ((a.zeroMul fits_a).zeroMul (fits_num 40)).zeroAdd
    ((b.zeroMul (fits_b sb)).zeroMul (fits_num 240))
  have n := (((((h.zeroMul fits_a).zeroMul (fits_num 45)).zeroAdd
    ((i.zeroMul (fits_b sb)).zeroMul (fits_num 15))).zeroAdd
    ((j.zeroMul fits_a).zeroMul (fits_num 24))).zeroAdd
    ((q.zeroMul (fits_b sb)).zeroMul (fits_num 8))).zeroAdd
    ((w.zeroMul ((fits_b sb).power 2)).zeroMul (fits_num 24))
  have d := p.zeroSub (((n.zeroMul fits_a).zeroMul (fits_b sb)).zeroMul (fits_k.power 2))
  have t := d.sub ((((fits_a.power 2).mul ((fits_b sb).power 2)).mul (fits_k.power 4)).mul (fits_num 40))
  let s : m.interval := ⟨0,by simpa only [Mark.interval,Set.mem_setOf_eq,mul_zero]
    using m.arc.origin⟩
  have impossible := zero_spec (t s) (mul_ne_zero (m.k_pos r s).ne' m.a_ne) e
  simp only [Pi.sub_apply,Pi.zero_apply,Pi.pow_apply,Pi.mul_apply,Nat.cast_ofNat,
    zero_sub,neg_eq_zero] at impossible
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ m.a_ne)
    (pow_ne_zero _ (right_ne_zero_of_mul m.laws.elliptic.ne')))
    (pow_ne_zero _ (m.k_pos r s).ne')) (by norm_num)) impossible

end QSR.Integration.LiveSx.Rings
