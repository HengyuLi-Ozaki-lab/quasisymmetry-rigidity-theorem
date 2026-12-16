import MulGy
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 180000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b g : ℂ}
variable {p : Reader h O s α D q ν b g}
variable {x y : K} {x₀ x₁ xq xν y₀ y₁ yq yν : ℂ}
def Flow (p : Reader h O s α D q ν b g) : Prop :=
    ∀ v∈intrinsic h, δ v= -(X h)*(s*D v)

theorem approx.wrap (e : p.approx x x₀ x₁ xq) (mx : x∈intrinsic h) :
    p.Jet x x₀ x₁ xq (p.read x) := ⟨mx,e,rfl⟩

theorem wm (h : Ready u m) : W h∈intrinsic h := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  exact l (first_coords h).2.1

theorem xm (h : Ready u m) : X h∈intrinsic h := by
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  exact l (first_coords h).2.2.2

theorem tm (h : Ready u m) : torque h/k h∈intrinsic h :=
  div_mem (torsion_mem h) (intrinsic_jets h 0).1

theorem riccati (e : s=(k h)⁻¹) (hd : p.Flow) {w S U A t V C : ℂ}
    (hw : p.approx (W h) w S 0) (hx : p.approx (X h) w U A)
    (ht : p.approx (torque h/k h) t V C) :
    (2-ν)*w*p.read (W h)=b*(A*S-2*m.a*C) := by
  have xj := hx.wrap (xm h)
  have wj := hw.wrap (wm h)
  have tj := ht.wrap (tm h)
  have d := (xj.neg.mul wj.euler).high
  rw [←hd _ (wm h)] at d
  have w2 := (wj.mul wj).high
  have tv := (p.param.mul tj).high
  have s4 : p.read (s^4)=0 := by
    have m := p.param.mul p.param
    have j := (m.mul m).high
    rw [show s^4=s*s*(s*s) by ring,j]
    ring
  have law : δ (W h)+c ((m.a:ℂ)*m.b)+W h*W h =
      c ((m.a:ℂ)*m.lam)*s^2-c ((m.a:ℂ)^2)*s^4-c (2*(m.a:ℂ))*(s*(torque h/k h)) := by
    rw [e]
    have r : δ (W h)+q68 h+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-
        (realInclusion m.a)^2/k h^4-2*(realInclusion m.a*torque h/k h^2) := shear_law h
    rw [←sq (W h),show c ((m.a:ℂ)*m.b)=q68 h from map_mul _ _ _,r]
    simp only [c,map_mul,map_pow,map_ofNat]
    change (c (m.a:ℂ))*c (m.lam:ℂ)/k h^2-c (m.a:ℂ)^2/k h^4-
      2*(c (m.a:ℂ)*torque h/k h^2)=_
    unfold c
    simp only [div_eq_mul_inv,inv_pow]
    ring
  have read := congrArg p.read law
  rw [map_add,map_add,d,p.const_zero,w2,map_sub,map_sub,p.scale,p.scale,p.scale,p.ss,s4,tv] at read
  linear_combination read

end QSR.Integration.Ord.AxisField.Lower.ReadingTi.Reader
