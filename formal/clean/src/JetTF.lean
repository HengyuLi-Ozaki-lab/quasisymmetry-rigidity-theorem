import MappingTF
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
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y : K} {d v w a b : ResidueField O}


/-- D=Eδ.  Γ(x;c)=(D−1)(x−c) kills terms proportional to E modulo E³. -/
noncomputable def act (E x : K) := E*δ x
noncomputable def gamma (E x : K) (c : ℂ) := act E x - (x-turn c)

structure Frame (h : Ready u m) (O : ValuationSubring K) (E s ρ : K)
    (d : ResidueField O) : Prop where
  co : ConstantsIn O
  me : E∈intrinsic h
  ms : Reduces O s 0
  ns : s≠0
  mr : ρ∈intrinsic h
  nr : ρ≠0
  es : E/s∈O
  rs : ρ/s∈O
  st : Reduces O (s^2/ρ) 0
  still : Still75 h O E
  log : LogW1e h O E
  dr : Reduces O (E*δ ρ/ρ) d

def Jet (p : Frame h O E s ρ d) (x : K) (v a : ResidueField O) : Prop :=
  ∃ c : ℂ, v=putConstant p.co c ∧ (x-turn c)/s∈O ∧ Reduces O (gamma E x c/ρ) a

variable {p : Frame h O E s ρ d}

theorem Jet.value (z : Jet p x v a) : Reduces O x v := by
  obtain ⟨c,rfl,m,_⟩ := z
  have sm := smulW1f p.ms m
  rw [mul_div_cancel₀ _ p.ns] at sm
  exact p.co.shift sm

theorem Jet.zero_rate (z : Jet p x v a) (eq : x=0) : a=0 := by
  have r := z.value
  obtain ⟨c,rfl,_,f⟩ := z
  subst x
  have ec : c=0 := by
    apply (putConstant p.co).injective
    rw [map_zero]
    exact r.unique (Reduces.zero O)
  rw [ec,gamma,act,map_zero,mul_zero,turn,map_zero,sub_zero,sub_zero,zero_div] at f
  exact f.unique (Reduces.zero O)

theorem Frame.const (p : Frame h O E s ρ d) (c : ℂ) :
    Jet p (turn c) (putConstant p.co c) 0 := by
  refine ⟨c,rfl,by rw [sub_self,zero_div];exact O.zero_mem,?_⟩
  have cx : δ (turn c)=0 := Derivation.map_algebraMap _ _
  rw [gamma,act,cx,mul_zero,sub_self,sub_zero,zero_div]
  exact Reduces.zero O

theorem Frame.lit (p : Frame h O E s ρ d) (n : ℕ) : Jet p n n 0 := by
  simpa only [turn,map_natCast] using p.const (n:ℂ)

theorem Jet.neg (z : Jet p x v a) : Jet p (-x) (-v) (-a) := by
  obtain ⟨c,rfl,m,f⟩ := z
  refine ⟨-c,(map_neg _ _).symm,?_,?_⟩
  · convert O.toSubring.neg_mem m using 1
    rw [turn,map_neg]
    unfold turn
    ring
  convert f.neg using 1
  unfold gamma act turn
  rw [map_neg,map_neg]
  ring

theorem Jet.add (z : Jet p x v a) (q : Jet p y w b) :
    Jet p (x+y) (v+w) (a+b) := by
  obtain ⟨c,rfl,m,f⟩ := z
  obtain ⟨l,rfl,n,g⟩ := q
  refine ⟨c+l,(map_add _ _ _).symm,?_,?_⟩
  · convert O.toSubring.add_mem m n using 1
    unfold turn
    rw [map_add]
    ring
  convert f.add g using 1
  unfold gamma act turn
  rw [map_add,map_add]
  ring

theorem Jet.sub (z : Jet p x v a) (q : Jet p y w b) :
    Jet p (x-y) (v-w) (a-b) := by
  simpa only [sub_eq_add_neg] using z.add q.neg

theorem Jet.mul (z : Jet p x v a) (q : Jet p y w b) :
    Jet p (x*y) (v*w) (a*w+v*b) := by
  have zx := z.value
  have qy := q.value
  obtain ⟨c,rfl,m,f⟩ := z
  obtain ⟨l,rfl,n,g⟩ := q
  refine ⟨c*l,(map_mul _ _ _).symm,?_,?_⟩
  · convert O.toSubring.add_mem (O.toSubring.mul_mem m (as_member qy))
      (O.toSubring.mul_mem (p.co c) n) using 1
    unfold turn
    rw [map_mul]
    ring
  have small := smulW1f p.st (O.toSubring.mul_mem m n)
  have combined := ((f.mul qy).add (zx.mul g)).add small
  rw [add_zero] at combined
  convert combined using 1
  unfold gamma act turn
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_mul]
  have s0 := p.ns
  have r0 := p.nr
  field_simp
  ring

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
