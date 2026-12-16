import HeadRAC
import HeadJAC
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
namespace SmallAC
open FaceZ




noncomputable def extraR {F : Type} [CommRing F] (c w x y f : F) :=
  (c-2*w^2+2*w*x)+(10*w-8*x)*y+4*(f+y^2)+4*y^2

noncomputable def extraJ {F : Type} [CommRing F] (c H w x d y f : F) :=
  -4*c*H-6*c-12*d+14*H*w^2+7*w^2-38*w*x+4*x^2+
    (-24*H*w+5*w+10*x)*y+(f+y^2)

noncomputable def gap (h : Ready u m) (r : Remaining) :=
  X h-hub m r*W h
noncomputable def scale (h : Ready u m) := (k h/torque h)^2
noncomputable def coef (h : Ready u m) (r : Remaining) :=
  scale h * gap h r
noncomputable def drift (h : Ready u m) (r : Remaining) :=
  scale h * (δ (X h)+3*W h*X h+hub m r*(q68 h-2*W h^2))

theorem foldR (h : Ready u m) (r : Remaining) (nt : torque h≠0) :
    (torque h)⁻¹^2*readW0q h r mainR =
      (4*realInclusion m.a)*(drift h r+
      extraR (q68 h) (W h) (X h) (speed h) (δ (speed h))) := by
  have dy : δ (δ (torque h))=(δ (speed h)+speed h^2)*torque h := by
    rw [speedRate,sub_add_cancel,div_mul_cancel₀ _ nt]
  have yt : δ (torque h)=speed h*torque h := (div_mul_cancel₀ _ nt).symm
  have cc : q68 h=realInclusion m.a*realInclusion m.b := rfl
  rw [readmainR,dy,yt,drift,cc,inv_pow,←div_eq_inv_mul,div_eq_iff (pow_ne_zero _ nt)]
  unfold extraR scale
  rw [div_pow]
  have u : k h^2/torque h^2 * torque h^2=k h^2 := div_mul_cancel₀ _ (pow_ne_zero _ nt)
  linear_combination -4*realInclusion m.a*(δ (X h)+3*W h*X h+
    hub m r*(realInclusion m.a*realInclusion m.b-2*W h^2))*u

theorem foldJ (h : Ready u m) (r : Remaining) (nt : torque h≠0) :
    (torque h)⁻¹^2*readW0q h r mainJ =
      (48*(realInclusion m.a)^2)*(coef h r*(3*gap h r-W h)+
      extraJ (q68 h) (hub m r) (W h) (X h) (δ (X h)) (speed h) (δ (speed h))) := by
  have dy : δ (δ (torque h))=(δ (speed h)+speed h^2)*torque h := by
    rw [speedRate,sub_add_cancel,div_mul_cancel₀ _ nt]
  have yt : δ (torque h)=speed h*torque h := (div_mul_cancel₀ _ nt).symm
  have cc : q68 h=realInclusion m.a*realInclusion m.b := rfl
  rw [readmainJ,dy,yt,cc,inv_pow,←div_eq_inv_mul,div_eq_iff (pow_ne_zero _ nt)]
  unfold extraJ coef scale gap
  rw [div_pow]
  have u : k h^2/torque h^2 * torque h^2=k h^2 := div_mul_cancel₀ _ (pow_ne_zero _ nt)
  linear_combination -48*(realInclusion m.a)^2*(X h-hub m r*W h)*(3*(X h-hub m r*W h)-W h)*u

theorem cleanLeft {x y : K} {a : ResidueField O}
    (u : Reduces O (x*y) 0) (p : Reduces O x a) (n : a≠0) : Reduces O y 0 := by
  have t := u.div p n
  rwa [mul_div_cancel_left₀ _ (p.nonzero n),zero_div] at t

theorem raw (r : Remaining) (rows : FieldRows h r) (v : Tags m r) (nt : torque h≠0)
    {s : K} (g : Box O s (torque h)⁻¹ 0 (symbolW0q h r)) :
    Reduces O (drift h r+extraR (q68 h) (W h) (X h) (speed h) (δ (speed h))) 0 ∧
    Reduces O (coef h r*(3*gap h r-W h)+
      extraJ (q68 h) (hub m r) (W h) (X h) (δ (X h)) (speed h) (δ (speed h))) 0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have p := reducedR r rows v g
  have q := reducedJ r rows v g
  rw [foldR h r nt] at p
  rw [foldJ h r nt] at q
  have a := g.co.specialize (m.a:ℂ)
  have na := (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact ⟨cleanLeft p ((num O 4).mul a) (mul_ne_zero (by norm_num) na),
    cleanLeft q ((num O 48).mul (a.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ na))⟩

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
