import SecondW4e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

open Polynomial

noncomputable def quadE (σ : ℕ → K) (φ : K) :=
  let a := σ 2
  let b := σ 3
  let l := σ 4
  let w := σ 11
  a*b*(b*l+2*σ 6-9-4*b*σ 8/a) + w*(((1+2*φ)*(3*l-σ 5))*(σ 0)-6*b*σ 7+
    w*(b*l-4*σ 6+2*b*σ 8/a+4+2*φ))

noncomputable def termE (σ : ℕ → K) (φ Y : K) :=
  let i := σ 0
  let a := σ 2
  let b := σ 3
  let l := σ 4
  let w := σ 11
  let m := i*(3*l-σ 5)
  a*(-2*i*a*b*l+8*i*a*σ 6-11*i*a-4*i*b*σ 8-l^2*w-6*i*σ 7*w) +
  a^2*σ 10*(-2*Y-2*a*b+2*m*w-3*φ*w*(w+m))

theorem omegaLink (σ : ℕ → K) (na : σ 2 ≠ 0) (φ : K) :
    omegaE.eval σ-φ*(7*force140 σ*(rhoW4a σ*σ 11)/2) =
      σ 10*termE σ φ (quadE σ φ) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  simp only [omegaE,Form65.eval,force140,rhoW4a,termE,quadE]
  push_cast
  field_simp [na]
  ring

theorem quadLink {σ : ℕ → K} {i : ℂ} {a b l q i₀ i₁ i₂ p : ℝ}
    (hi : σ 0 = algebraMap ℂ K i) (ha : σ 2 = realInclusion a) (hb : σ 3 = realInclusion b)
    (hl : σ 4 = realInclusion l) (hq : σ 5 = realInclusion q)
    (h₀ : σ 6 = realInclusion i₀) (h₁ : σ 7 = realInclusion i₁) (h₂ : σ 8 = realInclusion i₂) :
    quadE σ (realInclusion p) = aeval (σ 11) (Transport4c.Test p i a b l q i₀ i₁ i₂) := by
  simp only [quadE,Transport4c.Test,Transport4c.c0,Transport4c.c1,Transport4c.c2,
    map_add,map_mul,aeval_C,aeval_X,hi,ha,hb,hl,hq,h₀,h₁,h₂]
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,
    map_add,map_sub,map_mul,map_div₀,map_ofNat,map_one]
  rfl

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

