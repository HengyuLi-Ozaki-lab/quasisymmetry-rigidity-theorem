import Early1D
import HeadH1D
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 640000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC

variable {r : Remaining}
noncomputable def moment (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  (m.a:ℂ)*((r.m₂ 0:ℂ)-2)+(m.b:ℂ)*r.m₂ 2

noncomputable def force (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  let a : ℂ := m.a
  let b : ℂ := m.b
  (30*a-a*r.m₂ 0-b*(a*m.lam-4*r.f₃ 2+17*r.m₂ 2))/(2*(a*b))

noncomputable def offset (m : Mark Ω B Ψ) (r : Remaining) : ℂ :=
  let a : ℂ := m.a
  let l : ℂ := m.lam
  let c := cst m
  let D := moment m r
  let F := force m r
  (2*c^2*F*l+2*c^2*l^2+c^2*r.n₂-4*c*F*D-5*c*D*l-2*c*a*l+6*D*a)/(2*c)

noncomputable def rad {E : Type} [_root_.Field E] (a c l D F w t f : E) :=
  c*t^2+6*w*f*t+(4*F*(w^2+c)-c*l)*t+4*f^2-3*l*f*w-2*F*l*(w^2+c)+a*l-a*D/c

noncomputable def adj {E : Type} [_root_.Field E] (c l D F N w t f : E) :=
  (2*c-w^2)*t^2-8*w*f*t+3*F*(w^2+c)*t+(-4*c*l+2*D)*t+
    (12*c*l-7*D)*f*w/c-F*(-c*l+2*D)*w^2/c+N

noncomputable def radial {E : Type} [_root_.Field E] (ι : ℂ →+* E) (m : Mark Ω B Ψ)
    (r : Remaining) (w t f : E) :=
  rad (ι (m.a:ℂ)) (ι (cst m)) (ι (m.lam:ℂ)) (ι (moment m r)) (ι (force m r)) w t f

noncomputable def adjoint {E : Type} [_root_.Field E] (ι : ℂ →+* E) (m : Mark Ω B Ψ)
    (r : Remaining) (w t f : E) :=
  adj (ι (cst m)) (ι (m.lam:ℂ)) (ι (moment m r)) (ι (force m r)) (ι (offset m r)) w t f

theorem na (m : Mark Ω B Ψ) : (m.a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr m.a_ne
theorem nb (m : Mark Ω B Ψ) : (m.b:ℂ)≠0 :=
  Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
theorem nc (m : Mark Ω B Ψ) : cst m≠0 := mul_ne_zero (na m) (nb m)

theorem unscale (co : ConstantsIn O) (c : ℂ) {v : K} (n : c≠0)
    (p : Reduces O (algebraMap ℂ K c*v) 0) : Reduces O v 0 := by
  have b := p.div (co.specialize c) ((map_ne_zero (putConstant co)).mpr n)
  rw [mul_div_cancel_left₀ _ ((map_ne_zero _).mpr n),zero_div] at b
  exact b

theorem late (rows : FieldRows h r) (s : Solo m r) (g : Good h O r) (v : Early h O r) :
    Late h O r := by
  have q := obtainedH r rows s g v
  unfold Small at q
  change Reduces O (readW0q h r tag10 * readW0q h r topH1) 0 at q
  rw [readtopH1,mul_comm] at q
  refine ⟨v,unscale g.co (-4*(m.a:ℂ)) (mul_ne_zero (by norm_num) (na m)) ?_⟩
  rw [map_mul,map_neg,map_ofNat]
  exact q

theorem fromH (co : ConstantsIn O) (v : Late h O r) :
    Reduces O (δ (δ (torque h)) -
       (W h*δ (torque h)+algebraMap ℂ K (force m r)*(W h^2+q68 h))) 0 := by
  have p := v.v10
  unfold Small at p
  rw [readtag10] at p
  refine unscale co (2*cst m) (mul_ne_zero (by norm_num) (nc m)) ?_
  have a := (map_ne_zero (algebraMap ℂ K)).mpr (na m)
  have b := (map_ne_zero (algebraMap ℂ K)).mpr (nb m)
  convert p using 1
  simp only [force,cst,evalInc,q68,map_add,map_mul,map_ofNat,map_sub,map_div₀]
  field_simp
  <;> ring

end QSR.Integration.Ord.AxisField.Lower.Bounded1
