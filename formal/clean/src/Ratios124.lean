import Assembly123
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7600000
set_option maxRecDepth 13000

/-- Rates of both ratios before passing to the residue field. -/
theorem ratios124 {O : ValuationSubring K} {ρ T G E V : K} {t μ : ResidueField O}
    (co : ConstantsIn O) (ng : G ≠ 0) (ne : E ≠ 0) (nu : μ ≠ 0)
    (st : Reduces O (T/G) t) (tiny : Reduces O (G^2/E) μ)
    (dt : Reduces O ((ρ*δ T-T)/E) ((1+μ*t*(3+4*t))/2))
    (dg : Reduces O ((ρ*δ G-G)/E) ((1+t)*μ))
    (vg : Reduces O (V/G) (-2*t-1)) (rate : ρ*δ E=(1-(V-1))*E) :
    Reduces O (ρ*δ (T/G)/G) ((1/μ+t+2*t^2)/2) ∧
    Reduces O (ρ*δ (G^2/E)/G) μ := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  constructor
  · convert (dt.sub (st.mul dg)).div tiny nu using 1
    · rw [deriv_div δ _ _ ng]
      field_simp
      ring
    · field_simp
      ring
  · convert (two.mul dg).add (vg.mul tiny) using 1
    · rw [deriv_div δ _ _ ne,← mul_div_assoc,mul_sub,mul_left_comm ρ (G^2),rate,
        Derivation.leibniz_pow]
      simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
      field_simp
      ring
    · ring

end QSR.Integration.Ord.AxisField.Lower
