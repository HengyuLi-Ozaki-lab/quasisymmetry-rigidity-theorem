import GlobalTF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTI
open FaceZ




section

open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps frame_x inputs normX normT term term_spec act coeff mainR mainH)
variable {E x y : K} {d v w a b : ResidueField O}


structure Panel (h : Ready u m) (O : ValuationSubring K) (E : K) (d : ResidueField O) :
    Prop extends Clock h O E where
  ik : Reduces O (((k h)⁻¹)^2/E) d

def Jet (p : Panel h O E d) (x : K) (v a : ResidueField O) : Prop :=
  ∃ c : ℂ, v=putConstant p.co c ∧ Reduces O ((x-turn c)/E) a

variable {p : Panel h O E d}

theorem Jet.value (z : Jet p x v a) : Reduces O x v := by
  obtain ⟨c,rfl,m⟩ := z
  have sm := smulW1f p.se (as_member m)
  rw [mul_div_cancel₀ _ p.ne] at sm
  exact p.co.shift sm

theorem Jet.zero_rate (z : Jet p x v a) (eq : x=0) : a=0 := by
  have r := z.value
  obtain ⟨c,rfl,f⟩ := z
  subst x
  have ec : c=0 := by
    apply (putConstant p.co).injective
    rw [map_zero]
    exact r.unique (Reduces.zero O)
  rw [ec,turn,map_zero,sub_zero,zero_div] at f
  exact f.unique (Reduces.zero O)

theorem Panel.const (p : Panel h O E d) (c : ℂ) :
    Jet p (turn c) (putConstant p.co c) 0 :=
  ⟨c,rfl,by rw [sub_self,zero_div];exact Reduces.zero O⟩

theorem Panel.lit (p : Panel h O E d) (n : ℕ) : Jet p n n 0 := by
  simpa only [turn,map_natCast] using p.const (n:ℂ)

theorem Jet.neg (z : Jet p x v a) : Jet p (-x) (-v) (-a) := by
  obtain ⟨c,rfl,f⟩ := z
  refine ⟨-c,(map_neg _ _).symm,?_⟩
  convert f.neg using 1
  unfold turn
  rw [map_neg]
  ring

theorem Jet.add (z : Jet p x v a) (q : Jet p y w b) :
    Jet p (x+y) (v+w) (a+b) := by
  obtain ⟨c,rfl,f⟩ := z
  obtain ⟨l,rfl,g⟩ := q
  refine ⟨c+l,(map_add _ _ _).symm,?_⟩
  convert f.add g using 1
  unfold turn
  rw [map_add]
  ring

theorem Jet.sub (z : Jet p x v a) (q : Jet p y w b) :
    Jet p (x-y) (v-w) (a-b) := by
  simpa only [sub_eq_add_neg] using z.add q.neg

theorem Jet.mul (z : Jet p x v a) (q : Jet p y w b) :
    Jet p (x*y) (v*w) (a*w+v*b) := by
  have qy := q.value
  obtain ⟨c,rfl,f⟩ := z
  obtain ⟨l,rfl,g⟩ := q
  refine ⟨c*l,(map_mul _ _ _).symm,?_⟩
  convert (f.mul qy).add ((p.co.specialize c).mul g) using 1
  unfold turn
  rw [map_mul]
  ring

theorem Jet.derive (z : Jet p x v a) (m : x∈intrinsic h) :
    Jet p (act E x) 0 a := by
  obtain ⟨c,_,f⟩ := z
  have w := p.still _ (div_mem (sub_mem m ((intrinsic h).algebraMap_mem c)) p.me) (as_member f)
  have u := w.add (p.de.mul f)
  rw [one_mul,zero_add] at u
  have e := congrArg δ (mul_div_cancel₀ (x-turn c) p.ne)
  have hc : δ (turn c)=0 := δ.map_algebraMap _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,hc,sub_zero] at e
  refine ⟨0,(map_zero _).symm,?_⟩
  rw [act,turn,map_zero,sub_zero,mul_div_cancel_left₀ _ p.ne]
  rw [mul_comm (δ E)] at u
  rw [←e]
  exact u

end

section

open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps frame_x inputs normX normT term term_spec act coeff mainR mainH)
variable {E x y : K} {d v w a b : ResidueField O}


open FastGe

def Tracks (p : Panel h O E d) (σ : ℕ → ResidueField O) (x : K) (a : FastGe.Dual) : Prop :=
  ∃ v k, Jet p x v k ∧ Correct σ v a.val ∧ Correct σ k a.rate

variable {p : Panel h O E d} {σ : ℕ → ResidueField O} {l m₁ : FastGe.Dual}

theorem Tracks.terms (nz : basis σ≠0) (t u : Term55)
    (g : Jet p x (term σ t) (term σ u)) :
    Tracks p σ x (FastGe.Dual.ofTerms t u) := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  exact ⟨_,_,g,term_spec σ nz t,term_spec σ nz u⟩

theorem Tracks.natural (p : Panel h O E d) (σ : ℕ → ResidueField O) (n : ℕ) :
    Tracks p σ n (.lit n) := by
  exact ⟨n,0,p.lit n,Correct.lit σ n,by simpa only [Nat.cast_zero] using Correct.lit σ 0⟩

theorem Tracks.neg (u : Tracks p σ x l) : Tracks p σ (-x) l.neg := by
  obtain ⟨_,_,j,e,v⟩ := u
  exact ⟨_,_,j.neg,e.neg,v.neg⟩

theorem Tracks.add (u : Tracks p σ x l) (v : Tracks p σ y m₁) :
    Tracks p σ (x+y) (l.add m₁) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.add k,e.plus f,w.plus s⟩

theorem Tracks.mul (u : Tracks p σ x l) (v : Tracks p σ y m₁) :
    Tracks p σ (x*y) (l.mul m₁) := by
  obtain ⟨_,_,j,e,w⟩ := u
  obtain ⟨_,_,k,f,s⟩ := v
  exact ⟨_,_,j.mul k,e.mul f,(w.mul f).plus (e.mul s)⟩

theorem Tracks.pow (u : Tracks p σ x l) (n : ℕ) :
    Tracks p σ (x^n) (l.power n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (show Tracks p σ 1 (.lit 1) by simpa only [Nat.cast_one] using natural p σ 1)
  | succ j ih => rw [pow_succ']; exact u.mul ih

theorem Tracks.eval (pt : ℕ → K) (inp : ℕ → FastGe.Dual)
    (ok : ∀ j, Tracks p σ (pt j) (inp j)) (q : Expr68) :
    Tracks p σ (q.read pt) (FastGe.Dual.expand inp q) := by
  induction q with
  | atom i => exact ok i
  | lit n => exact natural p σ n
  | neg _ ih => exact ih.neg
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pow _ n a => exact a.pow n

theorem Tracks.infer (nz : basis σ≠0)
    (u : Tracks p σ x l) (eq : x=0) (t : Term55)
    (chk : zeroCheck ((runCode t).plus l.rate.neg)=true) :
    term σ t=0 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  obtain ⟨_,_,j,_,z⟩ := u
  have h := (term_spec σ nz t).plus z.neg
  rw [j.zero_rate eq,neg_zero,add_zero] at h
  exact zero_spec h nz chk


end

end CommonTI
end QSR.Integration.Ord.AxisField.Lower
