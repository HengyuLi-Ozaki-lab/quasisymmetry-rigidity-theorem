import Data105
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7800000
set_option maxRecDepth 12000

private theorem quotient105 {ρ E P : K} (ne : E ≠ 0) (rate : ρ*δ E=(1-P)*E) (W : K) :
    ρ*δ (W/E) = ρ*δ W/E-(1-P)*(W/E) := by
  rw [deriv_div δ _ _ ne]
  field_simp
  linear_combination -E*W*rate

/-- First variation of the transported product in case I. No comparison
between the curvature scale and σ enters the formula. -/
theorem y105 {O : ValuationSubring K} (co : ConstantsIn O)
    {ρ E T V G σ : K} {z g : ResidueField O}
    (s : Seed105 O ρ E T V G σ z g) (b : Base105 O ρ E T V G σ z g) :
    let B := V+T+G
    let P := V-1
    let M := 2*B+G*T+2*T*(T+1)
    let Y := P*M/E
    Reduces O ((ρ*δ Y+Y-G*P/E)/σ) (-6*z-3*g) := by
  intro B P M Y
  let x := (ρ*δ T-(-(1+T)*B+T*G))/E
  let y := (ρ*δ B-(-(1+T+2*P)*B))/E
  let w := (ρ*δ G-(-(P+T)*G))/E
  have prod : G*P*(B+T)/E = (y-x-w)*M+P*(2*y+w*T+(G+4*T+2)*x)-
      (4*B-3*G)*Y-ρ*δ (P*M)/E :=
    product103 (ρ:=ρ) (B:=B) (V:=V) (T:=T) (G:=G) rfl s.ne
  have dr : ρ*δ Y = ρ*δ (P*M)/E-(1-P)*Y := quotient105 s.ne s.rate (P*M)
  have law : ρ*δ Y+Y-G*P/E =
      (y-x-w)*M+P*(2*y+w*T+(G+4*T+2)*x)-
      (4*B-3*G-P)*Y-(G*P/E)*(B+T+1) := by
    rw [dr]
    linear_combination prod
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have sol : Reduces O x 0 ∧ Reduces O y (-1) ∧ Reduces O w 0 ∧ Reduces O Y 1 := by
    obtain ⟨rx,ry,rw,rY⟩ := s.sol
    refine ⟨?_,?_,rw,?_⟩
    · convert rx using 1
      ring
    · convert ry using 1
      ring
    · convert rY using 1
      ring
  obtain ⟨rx,ry,rw,rY⟩ := sol
  have first := ((ry.sub rx).sub rw).mul b.sm
  have next := b.sp.mul (((two.mul ry).add (rw.mul s.rt)).add
    (((s.rg.add (four.mul s.rt)).add two).mul rx))
  have coeff := (((four.mul b.sb).sub (three.mul s.sg)).sub b.sp).mul rY
  have tail := b.sq.mul (b.sb.add s.sz)
  rw [law]
  convert ((first.add next).sub coeff).sub tail using 1
  · unfold M B P
    ring
  · ring

end QSR.Integration.Ord.AxisField.Lower

