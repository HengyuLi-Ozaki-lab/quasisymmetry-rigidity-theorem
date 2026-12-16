import FocusGTP
import FocusFTP
import AltBaseTM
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
namespace CommonTP
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL CommonTM Bound0y
variable {r : Remaining} {χ : ℂ}

theorem rich (s : Site h r O χ) (rows : FieldRows h r) :
    let φ := putConstant s.co
    let a := φ (m.a:ℂ)
    let b := φ (m.b:ℂ)
    let t := φ (beta m r χ:ℂ)
    let v := φ (gamma m r χ:ℂ)
    valGate a b (φ (m.lam:ℂ)) (φ (r.K₀:ℂ)) (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ))
      (φ (r.m₂ 2:ℂ)) (φ (r.f₃ 2:ℂ)) (φ χ) t 0 0 0=0 ∧
    valBand (φ χ*(v+a*b)) a b (φ (m.lam:ℂ)) (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ))
      (φ χ) v (v+a*b) (-2*(a*b)) t 0 0=0 ∧
    valOriginGlint a b (φ (m.lam:ℂ)) (φ (r.K₀:ℂ)) (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ))
      (φ (r.m₂ 0:ℂ)) (φ (r.m₂ 2:ℂ)) (φ (r.f₃ 0:ℂ)) (φ (r.f₃ 2:ℂ)) (φ χ)=0 ∧
    calcF a b (φ (m.lam:ℂ)) (φ (r.K₀:ℂ)) (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ))
      (φ (r.m₂ 0:ℂ)) (φ (r.m₂ 2:ℂ)) (φ (r.f₃ 0:ℂ)) (φ (r.f₃ 2:ℂ)) (φ χ) t v=0 ∧
    calcG a b (φ (m.lam:ℂ)) (φ (r.K₀:ℂ)) (φ (r.p₂ 0:ℂ)) (φ (r.p₂ 2:ℂ))
      (φ (r.m₂ 0:ℂ)) (φ (r.m₂ 2:ℂ)) (φ (r.f₃ 0:ℂ)) (φ (r.f₃ 2:ℂ))
      (φ (r.n₂:ℂ)) (φ χ) t v=0 := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  obtain ⟨rt,rx,_⟩ := s.base rows
  have pr := s.eqs rows rx rt
  obtain ⟨head,tail⟩ := glint s rows
  have y := congrArg (putConstant s.co) head
  unfold valOriginGlint at y
  simp only [map_zero,map_mul,map_neg,map_pow,map_ofNat,map_add,map_sub] at y
  have f := (read_expr eqLast (s.surf rows rx rt)).unique (s.last rows)
  have g := (read_expr eqGlint (s.surf rows rx rt)).unique tail
  let t := putConstant s.co (beta m r χ:ℂ)
  let v := putConstant s.co (gamma m r χ:ℂ)
  let σ := stockTP s.co m r χ t v
  have hp := view_map s.co m r χ t v
  have f₀ := (congrArg (fun ρ : ℕ → ResidueField O => eqLast.read ρ) hp).trans
    ((expr_equal68 σ viewSrc eqLast projF CommonTP.checkF).trans (expandF σ))
  have g₀ := (congrArg (fun ρ : ℕ → ResidueField O => eqGlint.read ρ) hp).trans
    ((expr_equal68 σ viewSrc eqGlint projG CommonTP.checkG).trans (expandG σ))
  exact ⟨pr.1,pr.2,y,f₀.symm.trans f,g₀.symm.trans g⟩

end CommonTP
end QSR.Integration.Ord.AxisField.Lower
