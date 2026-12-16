import RiccatiSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa

def Finite (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → k h∈O → Z₀ h∈O ∧ δ (point h)∈O

theorem in_x (co : ConstantsIn O) (ik : k h∈O) (iz : Z₀ h∈O) : point h∈O := by
  have i := (Z_iff co ik).mpr iz
  have ic := c_mem h co
  rw [point,div_eq_mul_inv,div_eq_mul_inv,←inv_pow]
  exact prod (dif (dif i (prod (prod ic (pwr ik)) (reciprocal co 2))) (pwr ic)) (pwr (ci h co))

theorem in_U (co : ConstantsIn O) (ik : k h∈O) : sqU h∈O := by
  rw [sqU,div_eq_mul_inv]
  exact prod (prod (numeral co 2) (pwr ik)) (ci h co)

theorem point_real (h : Ready u m) : conjugateK (point h)=point h := by
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  have rc : conjugateK (q68 h)=q68 h := by
    unfold q68
    rw [map_mul,conjugateK_constant,conjugateK_constant,Complex.conj_ofReal,Complex.conj_ofReal]
  simp only [point,U₀,map_sub,map_mul,map_div₀,map_ofNat,map_pow,realP,rc,rk]

theorem realU (h : Ready u m) : conjugateK (sqU h)=sqU h := by
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  have rc : conjugateK (q68 h)=q68 h := by
    unfold q68
    rw [map_mul,conjugateK_constant,conjugateK_constant,Complex.conj_ofReal,Complex.conj_ofReal]
  simp only [sqU,U₀,map_mul,map_div₀,map_ofNat,map_pow,rc,rk]

theorem quadratic {r : Remaining} (rows : FieldRows h r) (ends : EndsW0j h)
    (pole : AllStrong h) (f : Finite h) :
    ∃ d : ℝ, sqU h=point h^2+realInclusion d := by
  have regular : ∀ O : ValuationSubring K, ConstantsIn O → sqU h-point h^2∈O := by
    intro O co
    by_cases ik : k h∈O
    · exact dif (in_U co ik) (pwr (in_x co ik (f O co ik).1))
    obtain ⟨w,b⟩ := atPole rows ends co (pole O co ik)
    exact b.readSquare
  have real : conjugateK (sqU h-point h^2)=sqU h-point h^2 := by
    rw [map_sub,map_pow,point_real,realU]
  obtain ⟨d,eq⟩ := real_of_regular real regular
  exact ⟨d,by linear_combination eq⟩

theorem at_finite {d : ℝ} (eq : sqU h=point h^2+realInclusion d)
    (co : ConstantsIn O) (im : point h∈O) : k h∈O := by
  apply square
  have i := prod (sum (pwr (n:=2) im) (regular co d))
    (prod (c_mem h co) (reciprocal co 2))
  rw [←eq,sqU] at i
  convert i using 1
  have g := nz h
  unfold U₀
  field_simp

theorem pointTrans {d : ℝ} (eq : sqU h=point h^2+realInclusion d)
    (tk : Transcendental ℂ (k h)) : Transcendental ℂ (point h) := by
  obtain ⟨O,co,bad⟩ := place_over_field ℂ tk
  intro alg
  haveI := IntermediateField.isAlgebraic_adjoin_simple alg.isIntegral
  have eq0 := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin ℂ {point h})
  have mw := IntermediateField.mem_adjoin_simple_self ℂ (point h)
  rw [eq0] at mw
  obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp mw
  exact bad (at_finite eq co (hv ▸ co v))

theorem val_mem (co : ConstantsIn O) (ik : k h∈O) (iz : Z₀ h∈O) : valY h∈O := by
  have i := mass_mem_of_regular co ik ((Z_iff co ik).mpr iz)
  rw [valY,div_eq_mul_inv]
  exact prod (prod (numeral co 2) i) (ci h co)

end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
