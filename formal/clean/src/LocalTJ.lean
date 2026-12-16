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
namespace CommonTJ
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps Local)

variable {χ c p w a b f : ℝ} {i : ℂ}

def Global (h : Ready u m) (χ c : ℝ) : Prop :=
  δ (U₀ h)+2*mass h-U₀ h^2/realInclusion χ=realInclusion c

noncomputable def mid (h : Ready u m) (χ : ℝ) (i : ℂ) := U₀ h-realInclusion χ*tilt h i
noncomputable def beta (p w : ℝ) (i : ℂ) : ℂ := p+i*(w:ℂ)/2
noncomputable def source (m : Mark Ω B Ψ) (χ c p w : ℝ) (i : ℂ) : ℂ :=
  beta p w i^2+(χ:ℂ)^2*(m.a:ℂ)*(m.b:ℂ)+(χ:ℂ)*((c:ℂ)+2*i*(m.a:ℂ))

noncomputable def C0 (m : Mark Ω B Ψ) (χ c p w : ℝ) : ℝ :=
  2*p^2-w^2/2+2*χ^2*m.a*m.b+3*χ*c

noncomputable def C1 (m : Mark Ω B Ψ) (χ p w : ℝ) : ℝ :=
  2*p*w+6*m.a*χ

noncomputable def gap (h : Ready u m) (χ c p w : ℝ) (i : ℂ) :=
  realInclusion χ*(mid h χ i-turn (beta p w i))-turn (source m χ c p w i)*eps h i

noncomputable def main (h : Ready u m) (χ p a : ℝ) :=
  realInclusion χ*δ (U₀ h)+U₀ h^2-2*realInclusion p*U₀ h-realInclusion a

noncomputable def phase (h : Ready u m) (χ p w a b : ℝ) :=
  main h χ p a ^ 2 + realInclusion w ^ 2 * U₀ h^2 + 2 * realInclusion w * realInclusion b * U₀ h

theorem marked (h : Ready u m) (i : ℂ) :
    U₀ h * tilt h i = mass h+turn i*realInclusion m.a := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  unfold U₀ CommonTB.tilt mass
  have e : k h^2*(k h)⁻¹^2=1 := by rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ nk)]
  linear_combination turn i*realInclusion m.a*e

theorem Global.eqn (f : Global h χ c) (n : χ≠0) :
    realInclusion χ*δ (U₀ h) = U₀ h^2 + realInclusion χ*(realInclusion c-2*mass h) := by
  have nz : realInclusion χ≠0 := (map_ne_zero _).mpr n
  have v := congrArg (fun z => realInclusion χ*z) f
  dsimp only at v
  rw [mul_sub,mul_div_cancel₀ _ nz] at v
  linear_combination v

theorem source_eq (m : Mark Ω B Ψ) (χ c p w : ℝ) (i : ℂ) :
    turn (source m χ c p w i) = turn (beta p w i)^2+
      realInclusion χ^2*realInclusion m.a*realInclusion m.b+
      realInclusion χ*(realInclusion c+2*turn i*realInclusion m.a) := by
  unfold turn source
  simp only [map_add,map_pow,map_mul,map_ofNat]
  rfl

theorem Global.shifted (f : Global h χ c) (n : χ≠0) (hi : i^2= -1) (p w : ℝ) :
    realInclusion χ*δ (mid h χ i)-turn (source m χ c p w i)=
    (mid h χ i-turn (beta p w i))*(mid h χ i+turn (beta p w i))+
      2*realInclusion m.a*(realInclusion χ)^2*shift h i*(k h)⁻¹^2 := by
  have z : δ (realInclusion χ)=0 := δ.map_algebraMap _
  have t : q68 h=realInclusion m.a*realInclusion m.b := rfl
  have r := CommonTB.law h hi
  rw [t] at r
  unfold mid
  rw [source_eq,map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,z]
  linear_combination f.eqn n+2*realInclusion χ*marked h i-(realInclusion χ)^2*r

theorem coeff (m : Mark Ω B Ψ) (χ c p w : ℝ) (hi : i^2= -1) :
    realInclusion (C0 m χ c p w)+turn i*realInclusion (C1 m χ p w) =
    2*turn (source m χ c p w i)+realInclusion χ*(realInclusion c+2*turn i*realInclusion m.a) := by
  have i2 : turn i^2= -1 := CommonTB.root (algebraMap ℂ K) hi
  have v : turn (beta p w i)=realInclusion p+turn i*realInclusion w/2 := by
    unfold turn beta
    rw [map_add,map_div₀,map_mul,map_ofNat]
    rfl
  rw [source_eq,v,C0,C1]
  simp only [map_add,map_mul,map_sub,map_div₀,map_pow,map_ofNat]
  linear_combination -((realInclusion w)^2/2)*i2

theorem Global.expand (f : Global h χ c) (n : χ≠0) (hi : i^2= -1) (nz : tilt h i≠0) (p w : ℝ) :
    main h χ p (C0 m χ c p w)-turn i*(realInclusion w*U₀ h+realInclusion (C1 m χ p w)) =
      2*(mid h χ i*(mid h χ i-turn (beta p w i))+gap h χ c p w i/eps h i) := by
  have v : turn (beta p w i)=realInclusion p+turn i*realInclusion w/2 := by
    unfold turn beta
    rw [map_add,map_div₀,map_mul,map_ofNat]
    rfl
  have q := coeff m χ c p w hi
  rw [main,gap,sub_div,mul_div_cancel_right₀ _ (show eps h i≠0 from inv_ne_zero nz),
    eps,div_inv_eq_mul,v,mid]
  linear_combination f.eqn n+2*realInclusion χ*marked h i-q

end CommonTJ
end QSR.Integration.Ord.AxisField.Lower
