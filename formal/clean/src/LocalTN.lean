import TightTM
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
namespace CommonTN
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL CommonTM
variable {r : Remaining} {χ : ℂ} {c g d j : ℝ}


noncomputable def balance (h : Ready u m) (c g : ℝ) :=
  (δ (U₀ h)+2*mass h)^2-4*realInclusion c*(realInclusion g)^2*U₀ h

noncomputable def energy (h : Ready u m) (c g : ℝ) :=
  Z₀ h-(U₀ h)^2/realInclusion c+(realInclusion g+q68 h)*U₀ h

theorem site_real (s : Site h r O χ) :
    realInclusion χ.re=turn χ ∧ χ.re≠0 := by
  refine ⟨?_,?_⟩
  · unfold realInclusion turn
    change algebraMap ℂ K (χ.re:ℂ)=_
    rw [s.lab.real]
  exact Complex.ofReal_ne_zero.mp (by rw [s.lab.real]; exact (CommonTL.label s.law).2)

theorem pair (_s : Site h r O χ) :
    turn (pairU m r χ)=turn χ*(realInclusion (gamma m r χ)+q68 h) := by
  rw [pairU,turn,map_mul,map_add,map_mul]
  rfl

theorem speed_identity (s : Site h r O χ) :
    δ (U₀ h)+2*mass h=2*rawU h*corrX h 0/eps h := by
  have n := s.clock.ne
  have w : W h=(eps h)⁻¹ := by rw [eps,inv_inv]
  rw [Time0t.du,corrX,rawX,Function.iterate_zero_apply,pow_one,show seed K 0= -1 by rfl,
    rawU,U₀,mass,w]
  field_simp
  ring

theorem local_balance (s : Site h r O χ) (rows : FieldRows h r) :
    balance h χ.re (gamma m r χ)∈O := by
  let a := realInclusion (gamma m r χ)
  have ha : a∈O := s.co _
  have hx := (s.low rows).1
  have hu := (s.low rows).2
  have hk : (corrX h 0-a)/eps h^2∈O := (s.tight_x rows).1
  have hf : (4:K)∈O := natCast_mem O.toSubring 4
  have p := O.toSubring.mul_mem (O.toSubring.mul_mem hf (as_member s.ru))
    (O.toSubring.add_mem (O.toSubring.mul_mem hu (O.pow_mem hx 2))
      (O.toSubring.mul_mem (O.toSubring.mul_mem (s.co χ) hk) (O.toSubring.add_mem hx ha)))
  rw [balance,speed_identity s,(site_real s).1]
  have n := s.clock.ne
  convert p using 1
  unfold a corrU rawU U₀ turn
  field_simp
  ring

theorem energy_calc {F : Type} [Field F] {k E c : F} (a g q : F)
    (nk : k≠0) (n : E≠0) (nc : c≠0) :
    ((k^2*E⁻¹)^2+a^2)/k^2-(k^2)^2/c+(g+q)*k^2 =
      a^2*k⁻¹^2-E^2*k^2*c⁻¹*(((E^2*k^2-c)/E^2-c*(g+q))/E^2) := by
  simp only [div_eq_mul_inv,←inv_pow]
  have uk : k^2*k⁻¹^2=1 := by rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 nk)]
  have ve : E^2*E⁻¹^2=1 := by rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero 2 n)]
  have dc := mul_inv_cancel₀ nc
  linear_combination (k^2*E⁻¹^2)*uk + (k^4*c⁻¹ + k^2*c⁻¹*((E^2*k^2-c)*E⁻¹^2-c*(g+q)))*ve -
    (k^2*(E⁻¹^2+g+q))*dc

theorem local_energy (s : Site h r O χ) (rows : FieldRows h r) (ik : k h∉O) :
    energy h χ.re (gamma m r χ)∈O := by
  have v := (s.tight_x rows).2
  have ic : (turn χ)⁻¹∈O := by rw [turn,←map_inv₀];exact s.co _
  have ia : realInclusion m.a∈O := s.co _
  have iu := O.pow_mem ((O.mem_or_inv_mem (k h)).resolve_left ik) 2
  have p := O.toSubring.sub_mem (O.toSubring.mul_mem (O.pow_mem ia 2) iu)
    (O.toSubring.mul_mem (O.toSubring.mul_mem (as_member s.ru) ic) v)
  have nc : turn χ≠0 := (map_ne_zero _).mpr (CommonTL.label s.law).2
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have n := s.clock.ne
  have w : W h=(eps h)⁻¹ := by rw [eps,inv_inv]
  rw [energy,(site_real s).1]
  convert p using 1
  rw [pair s]
  unfold Z₀ K₀ U₀ mass corrU rawU
  rw [w]
  exact energy_calc _ _ _ nk n nc

end CommonTN
end QSR.Integration.Ord.AxisField.Lower
