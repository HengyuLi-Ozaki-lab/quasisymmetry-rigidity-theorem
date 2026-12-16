import FinalTc
import LiftGi

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe.Up
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


structure Shift (h : Ready u m) (O : ValuationSubring K) where
  p : Probe h O
  x : ℂ
  ix : p.Jet (X h) x 0
  ik : p.Jet (k h)⁻¹ 0 0
  small : Reduces O (p.M/k h) 0
  tiny : Reduces O (k h)⁻¹ 0

namespace Shift
variable {p : Shift h O} {a b v z : ℂ} {f g : K}

noncomputable def ν (p : Shift h O) := p.p.ν+p.x

structure Jet (p : Shift h O) (f : K) (a v : ℂ) : Prop where
  mem : f∈intrinsic h
  init : Reduces O f (putConstant p.p.co a)
  rest : ∃ B, p.p.Jet (k h*(f-c a)) B v

theorem constant (p : Shift h O) (a : ℂ) : p.Jet (c a) a 0 := by
  refine ⟨(intrinsic h).algebraMap_mem _,p.p.co.specialize _,0,?_⟩
  rw [sub_self,mul_zero]
  simpa only [show c 0=0 from map_zero _] using p.p.constant 0

theorem lit (p : Shift h O) (n : ℕ) : p.Jet n n 0 := by
  simpa only [c,map_natCast] using p.constant n

theorem Jet.add (u : p.Jet f a v) (y : p.Jet g b z) : p.Jet (f+g) (a+b) (v+z) := by
  obtain ⟨l,r⟩ := u.rest
  obtain ⟨i,j⟩ := y.rest
  refine ⟨add_mem u.mem y.mem,by rw [map_add]; exact u.init.add y.init,l+i,?_⟩
  rw [show k h*(f+g-c (a+b))=k h*(f-c a)+k h*(g-c b) by unfold c;rw [map_add];ring]
  exact r.add j

theorem Jet.neg (u : p.Jet f a v) : p.Jet (-f) (-a) (-v) := by
  obtain ⟨l,r⟩ := u.rest
  refine ⟨neg_mem u.mem,by rw [map_neg]; exact u.init.neg,-l,?_⟩
  rw [show k h*(-f-c (-a))= -(k h*(f-c a)) by unfold c;rw [map_neg];ring]
  exact r.neg

theorem Jet.mul (u : p.Jet f a v) (y : p.Jet g b z) : p.Jet (f*g) (a*b) (v*b+a*z) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  obtain ⟨l,r⟩ := u.rest
  obtain ⟨i,j⟩ := y.rest
  have d := ((r.mul (p.p.constant b)).add ((p.p.constant a).mul j)).add (p.ik.mul (r.mul j))
  simp only [mul_zero,zero_mul,add_zero,zero_add] at d
  refine ⟨mul_mem u.mem y.mem,by rw [map_mul]; exact u.init.mul y.init,l*b+a*i,?_⟩
  rw [show k h*(f*g-c (a*b))=k h*(f-c a)*c b+c a*(k h*(g-c b))+
        (k h)⁻¹*(k h*(f-c a)*(k h*(g-c b))) by
    unfold c;rw [map_mul];field_simp;ring]
  exact d

theorem Jet.derive (u : p.Jet f a v) : p.Jet (δ f) 0 (-p.ν*v) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  obtain ⟨l,r⟩ := u.rest
  have d := r.derive.sub (p.ix.mul r)
  have dx : X h=δ (k h)/k h := rfl
  have da : δ (c a)=0 := δ.map_algebraMap a
  have df : δ (k h*(f-c a))-X h*(k h*(f-c a))=k h*δ f := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_sub,da,dx]
    field_simp;ring
  rw [df,zero_mul,zero_add,show -(p.p.ν)*v-p.x*v= -p.ν*v by unfold ν;ring] at d
  have y := smulW1f p.tiny d.member
  rw [inv_mul_cancel_left₀ nk] at y
  refine ⟨intrinsic_stable h _ u.mem,by rw [map_zero];exact y,0-p.x*l,?_⟩
  rw [show c 0=0 from map_zero _,sub_zero]
  exact d

theorem Jet.vanish (u : p.Jet f a v) (m2 : k h^2*f ∈O) : a=0 ∧ v=0 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have y := smulW1f p.tiny m2
  rw [show (k h)⁻¹*(k h^2*f)=k h*f by field_simp;ring] at y
  have j := smulW1f y (as_member p.tiny)
  rw [show k h*f*(k h)⁻¹=f by field_simp] at j
  have z := (map_eq_zero_iff (putConstant p.p.co) (putConstant p.p.co).injective).mp
    (u.init.unique j)
  obtain ⟨l,r⟩ := u.rest
  rw [z,show c 0=0 from map_zero _,sub_zero] at r
  have w := smulW1f p.small m2
  rw [show p.p.M/k h*(k h^2*f)=p.p.M*(k h*f) by field_simp;ring] at w
  exact ⟨z,(r.constant_value y w).2⟩

end Shift
end QSR.Integration.Ord.AxisField.Lower.FastGe.Up
