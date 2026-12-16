import Base37

/-! In both traces the two evaluations use the same radial coordinate.
It cancels before estimating the difference, so no weight-zero assumption
on the radial coordinate is necessary. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2100000

namespace TraceDiff

def Gap (l : IntermediateField ℂ K) (x y : K) := x-y ∈ l

namespace Gap
variable {l : IntermediateField ℂ K} {x y a b : K}

theorem same (v : K) : Gap l v v := by rw [Gap,sub_self]; exact zero_mem l

theorem add (e : Gap l x y) (d : Gap l a b) : Gap l (x+a) (y+b) := by
  rw [Gap,add_sub_add_comm]
  exact add_mem e d

theorem sub (e : Gap l x y) (d : Gap l a b) : Gap l (x-a) (y-b) := by
  rw [Gap,sub_sub_sub_comm]
  exact sub_mem e d

theorem neg (e : Gap l x y) : Gap l (-x) (-y) := by
  rw [Gap,neg_sub_neg,← neg_sub]
  exact neg_mem e

theorem left (e : Gap l x y) (v : a ∈ l) : Gap l (a*x) (a*y) := by
  rw [Gap,← mul_sub]
  exact mul_mem v e

theorem div (e : Gap l x y) (v : a ∈ l) : Gap l (x/a) (y/a) := by
  rw [Gap,← sub_div]
  exact div_mem e v

end Gap

theorem traces {l : IntermediateField ℂ K} {c : DataG} {p q : Slots} (s : K)
    (k : c.k ∈ l) (j : c.j ∈ l) (a : c.a ∈ l) (b : c.b ∈ l)
    (d : c.d ∈ l) (e : c.e ∈ l) (t : c.t ∈ l)
    (U : c.U ∈ l) (V : c.V ∈ l) (W : c.W ∈ l) (Z : c.Z ∈ l)
    (hu : Gap l p.u q.u) (hw : Gap l p.w q.w) (hr : Gap l p.r q.r)
    (hh : Gap l p.h q.h) (hv : Gap l p.v q.v) (hl : Gap l p.l q.l) :
    Gap l (c.yTrace p s) (c.yTrace q s) ∧ Gap l (c.mTrace p s) (c.mTrace q s) := by
  have two : (2:K) ∈ l := by simpa using l.natCast_mem 2
  have three : (3:K) ∈ l := by simpa using l.natCast_mem 3
  have six : (6:K) ∈ l := by simpa using l.natCast_mem 6
  have kk := pow_mem k 2
  have kj := mul_mem k j
  have Lc : c.L ∈ l := add_mem (div_mem (one_mem l) kk) (mul_mem kk (pow_mem j 2))
  have uv := (hu.left t).add (hv.left b)
  have wr := (((hv.left (neg_mem t)).add (hr.left (mul_mem two b))).sub
    (hu.left (mul_mem two a))).div k
  have wl := ((hw.left t).add (hl.left (mul_mem two b))).sub (hh.left (mul_mem two a))
  have rv := (hr.left t).sub (hv.left a)
  have uv0 := (hu.left W).add (hh.left Z)
  have wv0 := (hw.left U).add (hv.left V)
  have n0 : Gap l (c.n0 p) (c.n0 q) :=
    ((((hh.left (neg_mem t)).add (hw.left b)).div k).add (uv.left kj)).add
      (((hu.left U).add (hh.left V)).left two)
  have n1 : Gap l (c.n1 p) (c.n1 q) :=
    (((wr.add (wl.left kj)).add (uv.left k)).add (wv0.left two)).add (uv0.left two)
  have n2 : Gap l (c.n2 p) (c.n2 q) :=
    ((((((hl.left (neg_mem t)).sub (hw.left a)).div k).add (rv.left kj)).add (wl.left k)).add
      (((hr.left U).add (hl.left V)).left two)).add (((hw.left W).add (hv.left Z)).left two)
  have n3 : Gap l (c.n3 p) (c.n3 q) :=
    (rv.left k).add (((hr.left W).add (hl.left Z)).left two)
  have e0 : Gap l (c.e0 p) (c.e0 q) :=
    ((((((uv.left k).sub uv0).left two).add wv0).sub wr).sub (wl.left kj)).neg
  have e1 : Gap l (c.e1 p s) (c.e1 q s) :=
    (((Gap.same (c.G*s)).sub (hv.left d)).sub (hr.left (div_mem (mul_mem two d) kk))).add
      (hl.left (mul_mem two (add_mem (mul_mem d j) (mul_mem k e))))
  have e2 : Gap l (c.e2 p) (c.e2 q) :=
    ((((hu.left two).sub (hw.left j)).left (mul_mem (mul_mem two k) d)).neg).add
      (hw.left (mul_mem kk e))
  have e3 : Gap l (c.e3 p) (c.e3 q) :=
    (((hw.sub (hr.left (mul_mem j two))).left (mul_mem k d)).neg).add (hr.left (mul_mem kk e))
  have C := mul_mem (mul_mem two kk) j
  have D := div_mem (mul_mem j kk) six
  have m0 := ((((n0.neg.div three).left (mul_mem (neg_mem three) kk)).add
      ((n1.neg.div three).left C)).sub ((n2.neg.div three).left Lc))
  have y0 := ((((n1.neg.div three).left (neg_mem kk)).add
      ((n2.neg.div three).left C)).sub ((n3.neg.div three).left (mul_mem three Lc)))
  exact ⟨((y0.add (e0.left (div_mem kk six))).sub (e1.left D)).add (e3.div k),
    ((m0.add (e0.left D)).sub (e1.left (div_mem Lc six))).add (e2.div (mul_mem two k))⟩

end TraceDiff

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

theorem trace_replace (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let c := coefficientsG h r
    let w := realQ h r
    let z := leadingQ h r f
    f.W 0 (c.yTrace w f.s - c.yTrace z f.s) ∧ f.W 0 (c.mTrace w f.s - c.mTrace z f.s) := by
  have a := quad_seq h r f rows mf
  have cf := coeff h r
  obtain ⟨x,y⟩ := TraceDiff.traces (l:=L h 1) (c:=coefficientsG h r)
    (p:=realQ h r) (q:=leadingQ h r f) f.s cf.km cf.jm cf.a cf.b cf.dk cf.dj cf.tau
    cf.bx.2.1 cf.bx.2.2 cf.bym.2.1 cf.bym.2.2
    (a.u0 0).error.base_mem (a.u1 0).error.base_mem (a.u2 0).error.base_mem
    (a.pure 0).error.base_mem (a.v0 0).error.base_mem (a.v1 0).error.base_mem
  exact ⟨Fiber.W.base x,Fiber.W.base y⟩

end QSR.Integration.Ord.AxisField.Third
