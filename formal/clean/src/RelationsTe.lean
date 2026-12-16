import NextTe
import ReadTe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGe
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}
variable {s U V₀ ρ z : ℂ}
variable {N α β η : ℝ}

def PairTe (h : Ready u m) (O : ValuationSubring K) (N α β η : ℝ) : Prop :=
  (P h)^2-realInclusion α*U₀ h-realInclusion β*P h∈O ∧
    δ (mass h)+2*realInclusion N*q68 h*U₀ h-realInclusion η*P h∈O

theorem mass_formulaTe (h : Ready u m) :
    δ (mass h)=2*X h*mass h+c ((m.a:ℂ)*m.lam)-c (2*(m.a:ℂ))*torque h-P h := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dw : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
          2*(realInclusion m.a*torque h/k h^2) := shear_law h
  rw [dm,P_expand,eq_sub_of_add_eq (eq_sub_of_add_eq dw)]
  unfold c U₀
  rw [map_mul,map_mul,map_ofNat]
  change 2*X h*mass h+_ = 2*X h*mass h+realInclusion m.a*realInclusion m.lam-
    2*realInclusion m.a*torque h-_
  field_simp
  ring

namespace RegTe
variable (b : RegTe h O w x t s U V₀)
include b

theorem shear_id : c w^2= -q68 h := by
  unfold c q68
  rw [←map_pow,b.sq,map_mul,map_neg,neg_mul]

theorem offset (o : orderOne h O (shearChange h w-c s))
    (two : orderOne h O (k h*(shearChange h w-c s)-c z)) :
    orderOne h O (P h-c (2*w*s)*k h-c (2*w*z+s^2)) := by
  have i := b.toTangent.inverse.scale (as_member b.eta)
  rw [←pow_two] at i
  have l := ((two.byLeft (b.co (2*w))).add
    (o.scale (O.toSubring.add_mem b.shear (b.co s)))).add (i.byLeft (b.co ((m.a:ℂ)^2)))
  convert l using 1
  rw [P_expand,←neg_eq_iff_eq_neg.mpr b.shear_id]
  unfold U₀ shearChange
  rw [show realInclusion m.a=c (m.a:ℂ) from rfl,div_eq_mul_inv,←inv_pow]
  simp only [c,map_mul,map_add,map_ofNat,map_pow]
  ring

theorem integral (sc : x=(N:ℂ)*w)
    (o : orderOne h O (shearChange h w-c s))
    (two : orderOne h O (k h*(shearChange h w-c s)-c z))
    (du : orderOne h O (devTe h (X h) x U))
    (α0 : (2*w*s)^2=(α:ℂ)) (β0 : 2*(2*w*z+s^2)=(β:ℂ))
    (η0 : 2*w*U+x*s=(η:ℂ)*(2*w*s)) :
    PairTe h O N α β η := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have d := b.offset o two
  let p := 2*w*s
  let l := 2*w*z+s^2
  let f := P h-c p*k h-c l
  have mf : f∈O := as_member (d.residue b.toTangent)
  have mk : k h*f∈O := d
  have ml : P h-c p*k h∈O := by
    simpa only [f,sub_add_cancel] using O.toSubring.add_mem mf (show c l∈O from b.co l)
  have α1 : c p^2=realInclusion α := by unfold c;rw [←map_pow,show p^2=(α:ℂ) from α0];rfl
  have β1 : 2*c l=realInclusion β := by
    change _=c (β:ℂ)
    rw [←β0,show l=2*w*z+s^2 from rfl];unfold c;rw [map_mul,map_ofNat]
  constructor
  · have b0 := O.toSubring.sub_mem (O.toSubring.add_mem (O.pow_mem mf 2)
        (O.toSubring.mul_mem (b.co (2*p)) mk)) (O.pow_mem (b.co l) 2)
    convert b0 using 1
    rw [←α1,←β1]
    unfold f U₀ c
    rw [map_mul _ (2:ℂ) p,map_ofNat]
    ring
  have j : 2*c w*c U+2*c x*c s-c (2*(m.a:ℂ))*c t-(c (η:ℂ)+1)*c p=0 := by
    have g : 2*w*U+2*x*s-2*(m.a:ℂ)*t-((η:ℂ)+1)*p=0 := by
      unfold p;linear_combination η0+b.balance
    have v := congrArg c g
    simp only [c,map_mul,map_add,map_sub,map_ofNat,map_one,map_zero] at v ⊢
    exact v
  have e : c x=realInclusion N*c w := by rw [sc];unfold c;rw [map_mul];rfl
  have a : δ (mass h)+2*realInclusion N*q68 h*U₀ h-realInclusion η*P h =
      c (2*w)*(k h*devTe h (X h) x U)+c (2*x)*(k h*(shearChange h w-c s))+
      c 2*(k h*(X h-c x))*shearChange h w+c ((m.a:ℂ)*m.lam)-
      c (2*(m.a:ℂ))*(k h*(torque h/k h-c t))-
      (c (η:ℂ)+1)*(P h-c p*k h) := by
    have tq : k h*(torque h/k h-c t)=torque h-k h*c t := by rw [mul_sub,mul_div_cancel₀ _ nk]
    rw [tq,mass_formulaTe,←neg_eq_iff_eq_neg.mpr b.shear_id]
    unfold mass U₀ devTe shearChange
    have rx : c (2*x)=2*c x := by unfold c;rw [map_mul,map_ofNat]
    have rw0 : c (2*w)=2*c w := by unfold c;rw [map_mul,map_ofNat]
    rw [rx,rw0,show c 2=2 from map_ofNat _ 2,show realInclusion η=c (η:ℂ) from rfl]
    rw [e] at j ⊢
    linear_combination k h*j
  rw [a]
  exact O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.add_mem
    (O.toSubring.add_mem (O.toSubring.mul_mem (b.co _) du) (O.toSubring.mul_mem (b.co _) o))
    (O.toSubring.mul_mem (O.toSubring.mul_mem (b.co _) (as_member b.ru)) b.shear)) (b.co _))
    (O.toSubring.mul_mem (b.co _) (as_member b.rv)))
    (O.toSubring.mul_mem (O.toSubring.add_mem (b.co _) O.one_mem) ml)
end RegTe
end QSR.Integration.Ord.AxisField.Lower.FastGe
