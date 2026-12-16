import DualGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

namespace Taylor
open FastGe

noncomputable def slots (q : Params) (d u v : ℂ) (i : ℕ) : ℂ :=
  if i=1 then d else if i=3 then q.B else if i=4 then q.D else if i=5 then q.N else
  if i=6 then u else if i=7 then v else 1

noncomputable def eps : Term55 := .div (.lit 7) (.lit 16)

noncomputable def xCoeff (j : ℕ) : FastGe.Dual :=
  .ofTerms (if j=0 then eps else .lit 0) (.mul (.pow (.neg (.atom 1)) j) (.atom 6))

noncomputable def driftT : ℕ → Term55 :=
  @Nat.rec (fun _=>Term55) (.atom 7) (fun j x =>
    .add (.mul (.sub eps (.atom 1)) x) (.mul (.pow eps j) (.atom 6)))

noncomputable def tCoeff (j : ℕ) : FastGe.Dual :=
  .ofTerms (.pow eps j) (driftT j)

noncomputable def scheme (i : ℕ) : FastGe.Dual :=
  if i=0 then .lit 0 else if i=1 then .ofTerms (.atom 3) (.lit 0) else
  if i=2 then .ofTerms (.atom 4) (.lit 0) else if i=3 then .ofTerms (.atom 5) (.lit 0) else
  if i=4 then .lit 1 else if i<10 then xCoeff (i-5) else
  if i<14 then tCoeff (i-10) else tCoeff 4

noncomputable def rateT (d u v : ℂ) : ℕ → ℂ :=
  @Nat.rec (fun _=>ℂ) v (fun j t=> (7/16-d)*t+(7/16)^j*u)

variable {s x x' : K} {p : Probe h O} {q : Params} {d u v : ℂ}
theorem nz (q : Params) (d u v : ℂ) : basis (slots q d u v)≠0 :=
  mul_ne_zero one_ne_zero one_ne_zero

theorem eval_eps (q : Params) (d u v : ℂ) :
    FastGe.eval (slots q d u v) eps=7/16 := by
  change ((7:ℕ):ℂ)/((16:ℕ):ℂ)=7/16
  simp only [Nat.cast_ofNat]

theorem xView (q : Params) (v : ℂ) (j : ℕ)
    (g : Tilt p s x x' (if j=0 then 7/16 else 0) ((-d)^j*u)) :
    View p s (slots q d u v) x x' (xCoeff j) := by
  apply View.terms (nz q d u v)
  change Tilt p s x x' (FastGe.eval _ (if j=0 then eps else .lit 0)) ((-d)^j*u)
  split_ifs with ij
  · rw [eval_eps];simpa only [if_pos ij] using g
  · change Tilt p s x x' ((0:ℕ):ℂ) _
    simpa only [Nat.cast_zero,if_neg ij] using g

theorem tView (q : Params) (d u v : ℂ) (j : ℕ)
    (g : Tilt p s x x' ((7/16)^j) (rateT d u v j)) :
    View p s (slots q d u v) x x' (tCoeff j) := by
  have z (k : ℕ) : FastGe.eval (slots q d u v) (driftT k)=rateT d u v k := by
    induction k with
    | zero => rfl
    | succ k a =>
      change (FastGe.eval (slots q d u v) eps-d)*FastGe.eval (slots q d u v) (driftT k)+
        FastGe.eval (slots q d u v) eps ^ k * u=(7/16-d)*rateT d u v k+(7/16)^k*u
      rw [eval_eps,a]
  apply View.terms (nz q d u v)
  change Tilt p s x x' ((FastGe.eval (slots q d u v) eps)^j) (FastGe.eval (slots q d u v) (driftT j))
  rw [eval_eps,z];exact g

end Taylor
end QSR.Integration.Ord.AxisField.Lower.FastGg
