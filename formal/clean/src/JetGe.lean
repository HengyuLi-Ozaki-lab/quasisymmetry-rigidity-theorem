import ProjectGe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O} {w : ResidueField O}

structure Probe (h : Ready u m) (O : ValuationSubring K) where
  co : ConstantsIn O
  log : LogW1e h O 1
  Λ : Projection h O
  M : K
  mm : M∈intrinsic h
  ν : ℂ

namespace Probe
variable {p : Probe h O}
noncomputable def drift (p : Probe h O) := δ p.M-c p.ν*p.M

structure Good (p : Probe h O) (x : K) : Prop where
  tiny : Reduces O x 0
  sq : Reduces O (p.M*x^2) 0
  rate : Reduces O (p.drift*x) 0

structure Jet (p : Probe h O) (x : K) (a v : ℂ) : Prop where
  mem : x ∈ intrinsic h
  good : p.Good (x-c a)
  value : p.Λ.read (p.M*(x-c a)) = v

variable {x y : K} {a b v z : ℂ}

theorem Good.times (g : p.Good x) (m : y∈O) : p.Good (x*y) := by
  refine ⟨smulW1f g.tiny m,?_,?_⟩
  · rw [mul_pow,←mul_assoc];exact smulW1f g.sq (O.pow_mem m _)
  · rw [←mul_assoc];exact smulW1f g.rate m

theorem Good.cross (g : p.Good x) (f : p.Good y) : Reduces O (p.M*(x*y)) 0 := by
  by_cases nx : x=0
  · rw [nx,zero_mul,mul_zero];exact Reduces.zero O
  by_cases ny : y=0
  · rw [ny,mul_zero,mul_zero];exact Reduces.zero O
  rcases O.mem_or_inv_mem (x/y) with h|h
  · convert smulW1f f.sq h using 1
    field_simp;ring
  · rw [inv_div] at h
    convert smulW1f g.sq h using 1
    field_simp;ring

theorem Good.add (g : p.Good x) (f : p.Good y) : p.Good (x+y) := by
  refine ⟨saddW1f g.tiny f.tiny,?_,?_⟩
  · convert saddW1f (saddW1f g.sq f.sq) (saddW1f (g.cross f) (g.cross f)) using 1
    ring
  · rw [mul_add];exact saddW1f g.rate f.rate

theorem Good.neg (g : p.Good x) : p.Good (-x) := by
  have a := g.times (O.toSubring.neg_mem O.one_mem)
  rwa [mul_neg_one] at a

theorem Good.derive (g : p.Good x) (mx : x∈intrinsic h) : p.Good (δ x) := by
  have t := p.log _ mx
  rw [one_mul] at t
  have a := g.times t
  rwa [show x*(δ x/x)=δ x from by
    by_cases j : x=0
    · rw [j,map_zero,zero_mul]
    exact mul_div_cancel₀ _ j] at a

theorem Jet.reduce (j : p.Jet x a v) : Reduces O x (putConstant p.co a) :=
  p.co.shift j.good.tiny

theorem Jet.member (j : p.Jet x a v) : x∈O := as_member j.reduce

theorem constant (p : Probe h O) (a : ℂ) : p.Jet (c a) a 0 := by
  refine ⟨(intrinsic h).algebraMap_mem a,?_,?_⟩
  · rw [sub_self]
    exact ⟨Reduces.zero O,by rw [zero_pow (by decide : 2≠0),mul_zero];exact Reduces.zero O,
      by rw [mul_zero];exact Reduces.zero O⟩
  rw [sub_self,mul_zero,map_zero]

theorem lit (p : Probe h O) (n : ℕ) : p.Jet n n 0 := by
  simpa only [c,map_natCast] using p.constant (n:ℂ)

theorem Jet.neg (j : p.Jet x a v) : p.Jet (-x) (-a) (-v) := by
  have e : -x-c (-a) = -(x-c a) := by unfold c;rw [map_neg];ring
  refine ⟨neg_mem j.mem,by rw [e];exact j.good.neg,?_⟩
  rw [e,mul_neg,map_neg,j.value]

theorem Jet.add (j : p.Jet x a v) (l : p.Jet y b z) : p.Jet (x+y) (a+b) (v+z) := by
  have e : x+y-c (a+b)=(x-c a)+(y-c b) := by unfold c;rw [map_add];ring
  refine ⟨add_mem j.mem l.mem,by rw [e];exact j.good.add l.good,?_⟩
  rw [e,mul_add,map_add,j.value,l.value]

theorem Jet.sub (j : p.Jet x a v) (l : p.Jet y b z) : p.Jet (x-y) (a-b) (v-z) := by
  simpa only [sub_eq_add_neg] using j.add l.neg

theorem Jet.mul (j : p.Jet x a v) (l : p.Jet y b z) : p.Jet (x*y) (a*b) (v*b+a*z) := by
  have e : x*y-c (a*b)=(x-c a)*y+(y-c b)*c a := by unfold c;rw [map_mul];ring
  refine ⟨mul_mem j.mem l.mem,by rw [e];exact (j.good.times l.member).add (l.good.times (p.co a)),?_⟩
  have u : p.M*(x*y-c (a*b)) = c b*(p.M*(x-c a))+c a*(p.M*(y-c b))+p.M*((x-c a)*(y-c b)) := by
    rw [e];ring
  rw [u,map_add,map_add,p.Λ.scale,p.Λ.scale,j.value,l.value,p.Λ.tiny (j.good.cross l.good)]
  ring

theorem Jet.derive (j : p.Jet x a v) : p.Jet (δ x) 0 (-p.ν*v) := by
  have ma : x-c a∈intrinsic h := sub_mem j.mem ((intrinsic h).algebraMap_mem _)
  have d : δ (x-c a)=δ x := by unfold c;rw [map_sub,Derivation.map_algebraMap,sub_zero]
  have z : c 0=0 := map_zero _
  refine ⟨intrinsic_stable h _ j.mem,?_,?_⟩
  · rw [z,sub_zero,←d]; exact j.good.derive ma
  have e : p.M*(δ x-c 0) = δ (p.M*(x-c a))-p.drift*(x-c a)-c p.ν*(p.M*(x-c a)) := by
    unfold drift
    rw [z,sub_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,d]
    ring
  rw [e,map_sub,map_sub,p.Λ.kill (mul_mem p.mm ma),p.Λ.tiny j.good.rate,p.Λ.scale,j.value]
  ring

theorem Jet.constant_value (j : p.Jet x a v)
    (rz : Reduces O x 0) (vz : Reduces O (p.M*x) 0) : a=0 ∧ v=0 := by
  have z : a=0 := (map_eq_zero_iff (putConstant p.co) (putConstant p.co).injective).mp
    (j.reduce.unique rz)
  have q := j.value
  rw [z,show c 0=0 from map_zero _,sub_zero,p.Λ.tiny vz] at q
  exact ⟨z,q.symm⟩

end Probe
end QSR.Integration.Ord.AxisField.Lower.FastGe
