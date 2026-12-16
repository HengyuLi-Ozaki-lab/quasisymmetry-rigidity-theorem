import PolynomialGg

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
variable {s : K}
def Near (O : ValuationSubring K) (s y : K) (a : ℂ) : Prop :=
  ∃ v : K, v∈O ∧ y=c a+s*v

namespace Near
variable {x y : K} {a b : ℂ}

theorem fixed (O : ValuationSubring K) (s : K) (a : ℂ) : Near O s (c a) a :=
  ⟨0,O.zero_mem,by rw [mul_zero,add_zero]⟩

theorem same (O : ValuationSubring K) (s : K) : Near O s s 0 :=
  ⟨1,O.one_mem,by rw [mul_one,show c 0=0 by exact map_zero _,zero_add]⟩

theorem add (f : Near O s x a) (g : Near O s y b) : Near O s (x+y) (a+b) := by
  obtain ⟨p,mp,rfl⟩ := f
  obtain ⟨q,mq,rfl⟩ := g
  refine ⟨p+q,O.toSubring.add_mem mp mq,?_⟩
  unfold c;rw [map_add];ring

theorem neg (f : Near O s x a) : Near O s (-x) (-a) := by
  obtain ⟨p,mp,rfl⟩ := f
  refine ⟨-p,O.toSubring.neg_mem mp,?_⟩
  unfold c;rw [map_neg];ring

theorem member (f : Near O s x a) (co : ConstantsIn O) (ms : s∈O) : x∈O := by
  obtain ⟨p,mp,rfl⟩ := f
  exact O.toSubring.add_mem (co a) (O.toSubring.mul_mem ms mp)

theorem limit (f : Near O s x a) (co : ConstantsIn O) (sm : Reduces O s 0) :
    Reduces O x (putConstant co a) := by
  obtain ⟨p,mp,rfl⟩ := f
  simpa only [add_zero] using (co.specialize a).add (smulW1f sm mp)

theorem mul (f : Near O s x a) (g : Near O s y b) (co : ConstantsIn O) (ms : s∈O) :
    Near O s (x*y) (a*b) := by
  have my := g.member co ms
  obtain ⟨p,mp,rfl⟩ := f
  obtain ⟨q,mq,rfl⟩ := g
  refine ⟨p*(c b+s*q)+c a*q,O.toSubring.add_mem (O.toSubring.mul_mem mp my)
    (O.toSubring.mul_mem (co a) mq),?_⟩
  unfold c;rw [map_mul];ring

theorem power (f : Near O s x a) (co : ConstantsIn O) (ms : s∈O) (n : ℕ) :
    Near O s (x^n) (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    simpa only [c,map_one] using fixed O s 1
  | succ n h => rw [pow_succ,pow_succ];exact h.mul f co ms
end Near

noncomputable def seed (p : Params) (i : ℕ) : ℂ :=
  if i=1 then 0 else if i=3 then p.B else if i=4 then p.D else if i=5 then p.N else 1

noncomputable def Curve.start (q : Curve) (p : Params) : ℂ := q.body.read (seed p)/q.den

theorem Curve.near (q : Curve) (p : Params) (co : ConstantsIn O) (ms : s∈O) :
    Near O s (q.atK p s) (q.start p) := by
  have h (e : Expr68) : Near O s (e.read (point p s)) (e.read (seed p)) := by
    induction e with
    | atom i =>
      change Near O s (point p s i) (seed p i)
      unfold point seed
      split_ifs <;> first | exact Near.fixed _ _ _ | exact Near.same _ _ |
        simpa only [c,map_one] using Near.fixed O s 1
    | lit n => simpa only [c,map_natCast] using Near.fixed O s (n:ℂ)
    | neg _ a => exact a.neg
    | add _ _ a b => exact a.add b
    | mul _ _ a b => exact a.mul b co ms
    | pow _ n a => exact a.power co ms n
  unfold atK start
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply (h _).mul _ co ms
  simpa only [c,map_inv₀,map_natCast] using Near.fixed O s ((q.den:ℂ)⁻¹)

theorem Curve.flat (q : Curve) (p : Params) :
    q.rate.start p=0 := by
  have z (e : Expr68) : (gradient e).read (seed p)=0 := by
    induction e with
    | atom i =>
      change Expr68.read (seed p) (if i=1 then .atom 1 else .lit 0)=0
      split_ifs
      · rfl
      · exact Nat.cast_zero
    | lit _ => exact Nat.cast_zero
    | neg e a =>
      change -(gradient e).read (seed p)=0
      rw [a,neg_zero]
    | add e f a b =>
      change (gradient e).read (seed p)+(gradient f).read (seed p)=0
      rw [a,b,add_zero]
    | mul e f a b =>
      change (gradient e).read (seed p)*f.read (seed p)+e.read (seed p)*(gradient f).read (seed p)=0
      rw [a,b,mul_zero,zero_mul,add_zero]
    | pow e n a =>
      change (n:ℂ)*((e.read (seed p))^(n-1)*(gradient e).read (seed p))=0
      rw [a,mul_zero,mul_zero]
  change (gradient _).read _/(q.den:ℂ)=0
  rw [z,zero_div]

noncomputable def rigid : Expr68 → Bool :=
  @Expr68.rec (fun _=>Bool) (fun i=>decide (i≠1)) (fun _=>true)
    (fun _ x=>x) (fun _ _ x y=>x&&y) (fun _ _ x y=>x&&y) (fun _ _ x=>x)

theorem Curve.frozen (q : Curve) (p : Params) (s : K) (ok : rigid q.body=true) :
    q.atK p s=c (q.start p) := by
  have h (e : Expr68) : rigid e=true → e.read (point p s)=c (e.read (seed p)) := by
    induction e with
    | atom i =>
      change decide (i≠1)=true → point p s i=c (seed p i)
      intro h
      have z := of_decide_eq_true h
      unfold point seed
      rw [if_neg z,if_neg z];split_ifs <;> first | rfl | exact (map_one _).symm
    | lit n => intro;exact (map_natCast _ n).symm
    | neg e a =>
      intro t
      change -e.read _=c (-e.read _)
      unfold c;rw [map_neg,a t]
    | add e f a b =>
      intro t
      change e.read _+f.read _=c (e.read _+f.read _)
      obtain ⟨i,j⟩ := Bool.and_eq_true _ _ |>.mp (show (rigid e && rigid f)=true from t)
      unfold c;rw [map_add,a i,b j]
    | mul e f a b =>
      intro t
      change e.read _*f.read _=c (e.read _*f.read _)
      obtain ⟨i,j⟩ := Bool.and_eq_true _ _ |>.mp (show (rigid e && rigid f)=true from t)
      unfold c;rw [map_mul,a i,b j]
    | pow e n a =>
      intro t
      change (e.read _)^n=c ((e.read _)^n)
      unfold c;rw [map_pow,a t]
  unfold atK start c
  rw [map_div₀,map_natCast,h q.body ok]
end Taylor
end QSR.Integration.Ord.AxisField.Lower.FastGg
