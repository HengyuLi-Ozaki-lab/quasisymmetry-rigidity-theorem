import BasicTM
import BandTM
import GateTM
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
namespace CommonTM
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

section
variable {F : Type} [Field F] [CharZero F]
variable {a b l K0 p r m2 f2 χ v ξ t : F}

noncomputable def beta0 (a b l K0 p r m2 f2 χ : F) : F :=
  -valGate a b l K0 p r m2 f2 χ 0 0 0 0/(a^2*(112*χ+784))

noncomputable def gamma0 (a b l p r χ t : F) : F :=
  -valBand (χ*(a*b)) a b l p r χ 0 (a*b) (-2*(a*b)) t 0 0/(16*a*χ*(χ+24))

theorem beta_unique (lab : Label χ ξ) (na : a≠0)
    (q : valGate a b l K0 p r m2 f2 χ t 0 0 0=0) :
    t=beta0 a b l K0 p r m2 f2 χ := by
  have z : 112*χ+784≠0 := by rcases lab with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 na) z)).mpr
  unfold valGate at *
  linear_combination q

theorem gamma_unique (lab : Label χ ξ) (na : a≠0)
    (profile : a*ξ-4*a*p+2*b*r+a*b*l=0)
    (q : valBand (χ*(v+a*b)) a b l p r χ v (v+a*b) (-2*(a*b)) t 0 0=0) :
    v=gamma0 a b l p r χ t := by
  have c := CommonTL.label lab.chart
  have z : χ+24≠0 := by rcases lab with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) na) c.2) z)).mpr
  unfold valBand at *
  linear_combination q-2*χ^2*v*profile+2*a*χ*v*c.1

end

noncomputable def beta (m : Mark Ω B Ψ) (r : Remaining) (χ : ℂ) : ℝ :=
  beta0 m.a m.b m.lam r.K₀ (r.p₂ 0) (r.p₂ 2) (r.m₂ 2) (r.f₃ 2) χ.re

noncomputable def gamma (m : Mark Ω B Ψ) (r : Remaining) (χ : ℂ) : ℝ :=
  gamma0 m.a m.b m.lam (r.p₂ 0) (r.p₂ 2) χ.re (beta m r χ)

theorem Label.real {χ v : ℂ} (t : Label χ v) : (χ.re:ℂ)=χ := by
  rcases t with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num

theorem Label.map {F G : Type} [Field F] [Field G] {χ v : F}
    (t : Label χ v) (φ : F →+* G) : Label (φ χ) (φ v) := by
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Label,map_ofNat]

theorem beta_map {F : Type} [Field F] [CharZero F]
    (t : Label χ (Bound0y.tag m r:ℂ)) (φ : ℂ →+* F) :
    φ (beta m r χ:ℂ)=beta0 (φ (m.a:ℂ)) (φ (m.b:ℂ)) (φ (m.lam:ℂ)) (φ (r.K₀:ℂ))
      (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ)) (φ (r.m₂ 2:ℂ)) (φ (r.f₃ 2:ℂ)) (φ χ) := by
  unfold beta beta0 valGate
  push_cast
  rw [t.real]
  simp only [map_mul,map_neg,map_add,map_sub,map_div₀,map_pow,map_zero,map_ofNat]

theorem gamma_map {F : Type} [Field F] [CharZero F]
    (t : Label χ (Bound0y.tag m r:ℂ)) (φ : ℂ →+* F) :
    φ (gamma m r χ:ℂ)=gamma0 (φ (m.a:ℂ)) (φ (m.b:ℂ)) (φ (m.lam:ℂ))
      (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ)) (φ χ) (φ (beta m r χ:ℂ)) := by
  unfold gamma gamma0 valBand
  push_cast
  rw [t.real]
  simp only [map_mul,map_neg,map_add,map_sub,map_div₀,map_pow,map_zero,map_ofNat]

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
