import ValidGg
import CutGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGg
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 145000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
namespace Taylor
variable {s y z u : K} {σ : ℕ → K}


open FastGe

structure Params where
  B : ℂ
  D : ℂ
  N : ℂ

noncomputable def point (p : Params) (s : K) (i : ℕ) : K :=
  if i=1 then s else if i=3 then c p.B else if i=4 then c p.D else if i=5 then c p.N else 1

theorem point_frame (p : Params) (co : ConstantsIn O) (sn : s≠0) (sm : Reduces O s 0) :
    Frame O s (point p s) := by
  refine ⟨co,sn,sm,rfl,show (1:K)*1=1 from one_mul _,?_⟩
  intro i
  unfold point
  split_ifs <;> first | exact O.one_mem | exact co _ | exact as_member sm

noncomputable def gradient : Expr68 → Expr68 :=
  @Expr68.rec (fun _=>Expr68) (fun i=> if i=1 then .atom 1 else .lit 0) (fun _=>.lit 0)
    (fun _ u=>.neg u) (fun x y u v=>.add (.mul u y) (.mul x v))
    (fun _ _ u v=>.add u v)
    (fun x n u=>.mul (.lit n) (.mul (.pow x (n-1)) u))

structure Curve where
  body : Expr68
  den : ℕ

noncomputable def Curve.rate (q : Curve) := Curve.mk (gradient q.body) q.den
noncomputable def Curve.atK (q : Curve) (p : Params) (s : K) := q.body.read (point p s)/q.den
noncomputable def Curve.code (q : Curve) := runCode (.div (q.body.term Term55.atom) (.lit q.den))

theorem expr_integral (f : Frame O s σ) (q : Expr68) : q.read σ ∈ O := by
  induction q with
  | atom i => exact f.integral i
  | lit n => simpa only [map_natCast] using f.co (n:ℂ)
  | neg _ a => exact O.toSubring.neg_mem a
  | add _ _ a b => exact O.toSubring.add_mem a b
  | mul _ _ a b => exact O.toSubring.mul_mem a b
  | pow _ n a => exact O.pow_mem a n

theorem Curve.valid (q : Curve) {p : Params} (f : Frame O s (point p s)) :
    Valid f (q.atK p s) q.code := by
  have nz : basis (point p s) ≠ 0 := by rw [f.bs];exact one_ne_zero
  refine Valid.start f ?_ ?_
  · unfold Curve.atK
    rw [div_eq_mul_inv]
    exact O.toSubring.mul_mem (expr_integral f q.body)
      (by simpa only [map_inv₀,map_natCast] using f.co ((q.den:ℂ)⁻¹))
  · have h := value_spec _ nz (.div (q.body.term Term55.atom) (.lit q.den))
    change Correct _ (FastGg.value _ (q.body.term Term55.atom)/(q.den:K)) _ at h
    rw [value_term] at h
    exact h

noncomputable def Curve.mono (n : ℕ) (p : Curve) := Curve.mk (.mul (.pow (.atom 1) n) p.body) p.den

theorem Curve.mono_eq (n : ℕ) (q : Curve) (p : Params) (s : K) :
    (q.mono n).atK p s = s^n*q.atK p s := by
  change s^n*q.body.read (point p s)/q.den = s^n*(q.body.read (point p s)/q.den)
  rw [mul_div_assoc]

theorem Curve.derivative (q : Curve) (p : Params) {b : K} (ds : δ s=b*s) :
    δ (q.atK p s) = b*q.rate.atK p s := by
  have e (x : Expr68) : δ (x.read (point p s)) = b*(gradient x).read (point p s) := by
    induction x with
    | atom i =>
      by_cases n : i=1
      · subst i;exact ds
      have z (a : ℂ) : δ (c a)=0 := Derivation.map_algebraMap δ a
      change δ (point p s i)=b*Expr68.read (point p s) (if i=1 then .atom 1 else .lit 0)
      rw [if_neg n]
      change δ (point p s i)=b*((0:ℕ):K)
      simp only [Nat.cast_zero,mul_zero]
      unfold point
      split_ifs <;> first | contradiction | exact z _ | exact show δ (1:K)=0 from by simpa only [map_one] using z 1
    | lit n =>
      change δ (n:K)=b*((0:ℕ):K)
      rw [Derivation.map_natCast,Nat.cast_zero,mul_zero]
    | neg x a =>
      change δ (-x.read (point p s))=b*(-(gradient x).read (point p s))
      rw [map_neg,a,mul_neg]
    | add x y a v =>
      change δ (x.read (point p s)+y.read (point p s))=
        b*((gradient x).read (point p s)+(gradient y).read (point p s))
      rw [map_add,a,v,mul_add]
    | mul x y a v =>
      change δ (x.read (point p s)*y.read (point p s))=
        b*((gradient x).read (point p s)*y.read (point p s)+x.read (point p s)*(gradient y).read (point p s))
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,a,v]
      ring
    | pow x n a =>
      change δ ((x.read (point p s))^n)=b*((n:K)*((x.read (point p s))^(n-1)*(gradient x).read (point p s)))
      rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,a]
      ring
  unfold Curve.atK
  rw [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,
    smul_eq_mul,Derivation.map_natCast,mul_zero,mul_zero,zero_add,e]
  change _=b*((gradient q.body).read (point p s)/q.den)
  ring

end Taylor
end QSR.Integration.Ord.AxisField.Lower.FastGg
