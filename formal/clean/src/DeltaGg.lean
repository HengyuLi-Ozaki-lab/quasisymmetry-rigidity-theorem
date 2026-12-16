import CenterGg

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
variable {s x y x' y' : K} {p : Probe h O} {a b u v : ℂ}
structure Drift (p : Probe h O) (s x : K) (u : ℂ) : Prop where
  good : p.Good x
  fine : Reduces O (s*p.M*x) 0
  value : p.Λ.read (p.M*x)=u

namespace Drift

theorem zero (p : Probe h O) (s : K) : Drift p s 0 0 := by
  have g := (p.constant 0).good
  rw [sub_self] at g
  refine ⟨g,by rw [mul_zero];exact Reduces.zero O,by rw [mul_zero,map_zero]⟩

theorem neg (f : Drift p s x u) : Drift p s (-x) (-u) := by
  refine ⟨f.good.neg,?_,by rw [mul_neg,map_neg,f.value]⟩
  rw [mul_neg]
  simpa only [neg_zero] using f.fine.neg

theorem add (f : Drift p s x u) (g : Drift p s y v) : Drift p s (x+y) (u+v) := by
  refine ⟨f.good.add g.good,?_,by rw [mul_add,map_add,f.value,g.value]⟩
  rw [mul_add]
  exact saddW1f f.fine g.fine

theorem sub (f : Drift p s x u) (g : Drift p s y v) : Drift p s (x-y) (u-v) := by
  simpa only [sub_eq_add_neg] using f.add g.neg

theorem factor (f : Drift p s x u) (sm : s∈O) (g : Near O s y b) :
    Drift p s (x*y) (u*b) := by
  have my := g.member p.co sm
  refine ⟨f.good.times my,by rw [←mul_assoc];exact smulW1f f.fine my,?_⟩
  obtain ⟨z,mz,rfl⟩ := g
  rw [show p.M*(x*(c b+s*z))=c b*(p.M*x)+s*p.M*x*z by ring,
    map_add,p.Λ.scale,f.value,p.Λ.tiny (smulW1f f.fine mz),add_zero,mul_comm]

theorem product (f : Drift p s x u) (g : Drift p s y v) : Drift p s (x*y) 0 := by
  have m := as_member g.good.tiny
  exact ⟨f.good.times m,by rw [←mul_assoc];exact smulW1f f.fine m,p.Λ.tiny (f.good.cross g.good)⟩

theorem derive (f : Drift p s x u) (mx : x∈intrinsic h) : Drift p s (δ x) (-p.ν*u) := by
  have z : c 0=0 := map_zero _
  have a : p.Jet x 0 u := ⟨mx,by rw [z,sub_zero];exact f.good,by rw [z,sub_zero];exact f.value⟩
  refine ⟨f.good.derive mx,?_,by simpa only [z,sub_zero] using a.derive.value⟩
  have b := p.log _ mx
  rw [one_mul] at b
  by_cases n : x=0
  · rw [n,map_zero,mul_zero];exact Reduces.zero O
  simpa only [mul_assoc,mul_div_cancel₀ _ n] using smulW1f f.fine b

theorem negligible (p : Probe h O) (sn : s≠0) (sm : s∈O) (m5 : s^5*p.M∈O)
    (e : Small O s x) : Drift p s x 0 := by
  have m : Reduces O x 0 := by
    convert smulW1f e (O.pow_mem sm 5) using 1
    field_simp
  have b : Reduces O (p.M*x) 0 := by
    convert smulW1f e m5 using 1
    field_simp;ring
  refine ⟨⟨m,?_,?_⟩,?_,p.Λ.tiny b⟩
  · rw [pow_two,←mul_assoc];exact smulW1f b (as_member m)
  · have r := p.log _ p.mm
    rw [one_mul] at r
    by_cases n : p.M=0
    · unfold Probe.drift;rw [n,map_zero,mul_zero,sub_zero,zero_mul];exact Reduces.zero O
    convert smulW1f b (O.toSubring.sub_mem r (p.co p.ν)) using 1
    unfold Probe.drift;field_simp;ring
  · rw [mul_assoc,mul_comm];exact smulW1f b sm

end Drift

structure Tilt (p : Probe h O) (s x x' : K) (a u : ℂ) : Prop where
  near : Near O s x' a
  drift : Drift p s (x-x') u

namespace Tilt

theorem exactBase (p : Probe h O) (n : Near O s x a) : Tilt p s x x a 0 :=
  ⟨n,by rw [sub_self];exact Drift.zero _ _⟩

theorem neg (f : Tilt p s x x' a u) : Tilt p s (-x) (-x') (-a) (-u) := by
  exact ⟨f.near.neg,by rw [show -x- -x'= -(x-x') by ring];exact f.drift.neg⟩

theorem add (f : Tilt p s x x' a u) (g : Tilt p s y y' b v) :
    Tilt p s (x+y) (x'+y') (a+b) (u+v) :=
  ⟨f.near.add g.near,by rw [show x+y-(x'+y')=x-x'+(y-y') by ring];exact f.drift.add g.drift⟩

theorem mul (f : Tilt p s x x' a u) (g : Tilt p s y y' b v) (sm : s∈O) :
    Tilt p s (x*y) (x'*y') (a*b) (u*b+a*v) := by
  refine ⟨f.near.mul g.near p.co sm,?_⟩
  have z := ((f.drift.factor sm g.near).add (g.drift.factor sm f.near)).add (f.drift.product g.drift)
  rw [add_zero,mul_comm v a,show (x-x')*y'+(y-y')*x'+(x-x')*(y-y')=x*y-x'*y' by ring] at z
  exact z

end Tilt
end Taylor
end QSR.Integration.Ord.AxisField.Lower.FastGg
