import FinalW4e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

noncomputable def poly (w : K) (x y z : ℂ) :=
  algebraMap ℂ K x + w*(algebraMap ℂ K y + w*algebraMap ℂ K z)

noncomputable def separated (d w L N : K) : Prop :=
  ∃ x y z u v b c f : ℂ,
    (x ≠ 0 ∨ z ≠ 0) ∧ c ≠ 0 ∧
    L = poly w x y 0 + d*poly w u v z ∧
    N = poly w b c 0 + d*poly w f 0 0

theorem splitProfile {σ : ℕ → K} {i a b l q j k n p : ℂ}
    (sq : i^2 = -1) (na : a ≠ 0) (hp : p=0 ∨ p=1) (nd : σ 10 ≠ 0)
    (hi : σ 0 = algebraMap ℂ K i) (ha : σ 2 = algebraMap ℂ K a)
    (hb : σ 3 = algebraMap ℂ K b) (hl : σ 4 = algebraMap ℂ K l)
    (hq : σ 5 = algebraMap ℂ K q) (h₀ : σ 6 = algebraMap ℂ K j)
    (h₁ : σ 7 = algebraMap ℂ K k) (h₂ : σ 8 = algebraMap ℂ K n) :
    let φ := algebraMap ℂ K p
    separated (σ 10) (σ 11) (termE σ φ (quadE σ φ)) (coeffN σ φ/σ 10) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro φ
  let x := a*i*(-2*a*b*l+8*a*j-11*a-4*b*n)
  let y := a*(-l^2-6*i*k)
  let z := a^2*(-2*b*l+8*j-4*b*n/a-8-7*p)
  let u := a^2*(-2*(a*b*(b*l+2*j-9-4*b*n/a))-2*a*b)
  let v := a^2*(-7*p*i*(3*l-q)+12*b*k)
  let h := -2*p*a*i*(3*l-q)
  let c := a*(3-2*p)
  refine ⟨x,y,z,u,v,h,c,a^2,?_,?_,?_,?_⟩
  · have link : z+i*x = a^2*(3-7*p) := by
      unfold z x
      rw [show i*(a*i*(-2*a*b*l+8*a*j-11*a-4*b*n))=
          a*i^2*(-2*a*b*l+8*a*j-11*a-4*b*n) by ring,sq]
      field_simp [na]
      ring
    by_cases nx : x=0
    · right
      rw [nx,mul_zero,add_zero] at link
      rw [link]
      exact mul_ne_zero (pow_ne_zero 2 na) (by rcases hp with rfl|rfl <;> norm_num)
    · exact .inl nx
  · exact mul_ne_zero na (by rcases hp with rfl|rfl <;> norm_num)
  · simp only [φ,x,y,z,u,v,termE,quadE,poly,hi,ha,hb,hl,hq,h₀,h₁,h₂,
      map_add,map_sub,map_mul,map_div₀,map_neg,map_pow,map_zero,map_ofNat]
    ring
  · simp only [φ,h,c,coeffN,rhoW4a,force140,poly,hi,ha,hl,hq,
      map_add,map_sub,map_mul,map_neg,map_pow,map_zero,map_ofNat]
    field_simp [nd]
    ring

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

