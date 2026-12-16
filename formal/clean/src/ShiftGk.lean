import TestRGi
import TestHGi
import TestJGi
import DualGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 870000000
set_option maxRecDepth 240000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
open FastGe FastGi
open FastGg.Taylor (Params View Drift Tilt Near)

noncomputable def packed {F : Type} [Mul F] (τ : ℕ → F) (i : ℕ) : F :=
  if i=3 then τ 0*τ 3 else τ i

noncomputable def raw (i : ℕ) : Term55 := .atom (i+3)
noncomputable def packedCode (i : ℕ) : Term55 :=
  if i=3 then .mul (raw 0) (raw 3) else raw i
noncomputable def test (a b : Expr68) :=
  zeroCheck (runCode (.sub (a.term raw) (b.term packedCode)))

theorem sound (a b : Expr68) (k : test a b=true) (τ : ℕ → K) :
    a.read τ=b.read (packed τ) := by
  let σ : ℕ → K := fun i=>if i<3 then 1 else τ (i-3)
  have nz : basis σ≠0 := mul_ne_zero one_ne_zero one_ne_zero
  have eq := zero_spec (FastGg.value_spec σ nz (.sub (a.term raw) (b.term packedCode))) nz k
  change FastGg.value σ (a.term raw)-FastGg.value σ (b.term packedCode)=0 at eq
  have f (i : ℕ) : FastGg.value σ (raw i)=τ i := by
    change σ (i+3)=_
    simp [σ]
  have g (i : ℕ) : FastGg.value σ (packedCode i)=packed τ i := by
    unfold packedCode packed
    split
    · exact congrArg₂ (·*·) (f 0) (f 3)
    exact f i
  rw [FastGg.value_term,FastGg.value_term,funext f,funext g] at eq
  exact sub_eq_zero.mp eq

noncomputable def slots (q : Params) (d u v z a : ℂ) (i : ℕ) : ℂ :=
  if i=1 then d else if i=3 then q.B else if i=4 then q.D else if i=5 then q.N else
  if i=6 then u else if i=7 then v else if i=8 then z else if i=9 then a else 1

noncomputable def eps : Term55 := .div (.lit 1) (.lit 2)
noncomputable def xCoeff (j : ℕ) : FastGe.Dual :=
  .ofTerms (if j=0 then eps else .lit 0) (.mul (.pow (.neg (.atom 1)) j) (.atom 6))
noncomputable def tCoeff (j : ℕ) : FastGe.Dual :=
  .ofTerms (if j=0 then .atom 5 else .lit 0) (.mul (.pow (.neg (.atom 1)) j) (.atom 7))

noncomputable def scheme (i : ℕ) : FastGe.Dual :=
  if i=0 then .lit 0 else if i=1 then .ofTerms (.atom 3) (.lit 0) else
  if i=2 then .ofTerms (.atom 4) (.lit 0) else if i=3 then .ofTerms (.lit 0) (.atom 9) else
  if i=4 then .ofTerms (.lit 1) (.atom 8) else if i<10 then xCoeff (i-5) else
  if i<14 then tCoeff (i-10) else tCoeff 4

variable {s x x' : K} {p : Probe h O} {q : Params} {d u v z a : ℂ}
theorem nz (q : Params) (d u v z a : ℂ) : basis (slots q d u v z a)≠0 :=
  mul_ne_zero one_ne_zero one_ne_zero

theorem xView (q : Params) (v z a : ℂ) (j : ℕ)
    (g : Tilt p s x x' (if j=0 then 1/2 else 0) ((-d)^j*u)) :
    View p s (slots q d u v z a) x x' (xCoeff j) := by
  apply View.terms (nz q d u v z a)
  change Tilt p s x x' (FastGe.eval _ (if j=0 then eps else .lit 0)) ((-d)^j*u)
  split_ifs with ij
  · change Tilt p s x x' (((1:ℕ):ℂ)/((2:ℕ):ℂ)) _
    simpa only [Nat.cast_one,Nat.cast_ofNat,if_pos ij] using g
  · change Tilt p s x x' ((0:ℕ):ℂ) _
    simpa only [Nat.cast_zero,if_neg ij] using g

theorem tView (q : Params) (u z a : ℂ) (j : ℕ)
    (g : Tilt p s x x' (if j=0 then q.N else 0) ((-d)^j*v)) :
    View p s (slots q d u v z a) x x' (tCoeff j) := by
  apply View.terms (nz q d u v z a)
  change Tilt p s x x' (FastGe.eval _ (if j=0 then .atom 5 else .lit 0)) ((-d)^j*v)
  split_ifs with ij
  · change Tilt p s x x' q.N _
    simpa only [if_pos ij] using g
  · change Tilt p s x x' ((0:ℕ):ℂ) _
    simpa only [Nat.cast_zero,if_neg ij] using g

end QSR.Integration.Ord.AxisField.Lower.FastGk
