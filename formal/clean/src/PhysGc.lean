import JetsGc
import ProjectGc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGb
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 65000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e s t : K} {κ : ResidueField O}

theorem physical (r : Remaining) (g : Chart h O e κ) (q p : Wt)
    (sm : Reduces O s 0) (tm : Reduces O t 0 ∨ (q=p ∧ t=1)) (eq : e=s*t)
    (mx : s^q.1*t^p.1*X h∈O) (mt : s^q.2*t^p.2*torque h∈O) :
    Frame O s t q p (symbolW0q h r) := by
  have nn := g.ne
  have ms : s*t ≠ 0 := eq ▸ nn
  have ns := left_ne_zero_of_mul ms
  have nt := right_ne_zero_of_mul ms
  have ia : (realInclusion m.a)⁻¹ ∈ O := by simpa only [map_inv₀] using g.co ((m.a:ℂ)⁻¹)
  have na : algebraMap ℂ K (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  refine ⟨g.co,sm,tm,ns,nt,basis_ne h r,?_,?_⟩
  · change (k h*realInclusion m.a)⁻¹∈O
    rw [mul_inv]
    exact O.toSubring.mul_mem g.st ia
  have kg (i : ℕ) : s ^ (i:ℤ)*t ^ (i:ℤ)*δ^[i] (k h)∈O := by
    rw [zpow_natCast,zpow_natCast,←mul_pow,←eq]
    simpa only [one_mul] using multW1i h g.lg (intrinsic_jets h 0).1
      (show 1 * k h ∈ O by rw [one_mul]; exact as_member g.hk) i
  have jg (i : ℕ) : s ^ ((i+1:ℕ):ℤ)*t ^ ((i+1:ℕ):ℤ)*δ^[i] (j h)∈O := by
    have a := as_member g.hw
    rw [shear] at a
    have j0 := O.toSubring.mul_mem ia a
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ * (e*(_*j h)) ∈ O.toSubring at j0
    rw [mul_left_comm,inv_mul_cancel_left₀ na] at j0
    rw [zpow_natCast,zpow_natCast,←mul_pow,←eq,pow_succ']
    exact multW1i h g.lg (intrinsic_jets h 0).2 j0 i
  have wg : s^(1:ℤ)*t^(1:ℤ)*W h∈O := by rw [zpow_one,zpow_one,←eq];exact as_member g.hw
  have re (x : ℝ) : s^(0:ℤ)*t^(0:ℤ)*realInclusion x∈O := by
    rw [zpow_zero,zpow_zero,one_mul,one_mul]; exact g.co (x:ℂ)
  have xg (i : ℕ) : s^(q.1+(i:ℤ))*t^(p.1+(i:ℤ))*δ^[i] (X h)∈O := by
    rw [zpow_add₀ ns,zpow_add₀ nt,zpow_natCast,zpow_natCast,mul_mul_mul_comm,←mul_pow,←eq]
    exact multW1i h g.lg (xmem h) mx i
  have tg (i : ℕ) : s^(q.2+(i:ℤ))*t^(p.2+(i:ℤ))*δ^[i] (torque h)∈O := by
    rw [zpow_add₀ ns,zpow_add₀ nt,zpow_natCast,zpow_natCast,mul_mul_mul_comm,←mul_pow,←eq]
    exact multW1i h g.lg (torsion_mem h) mt i
  intro i hi
  interval_cases i
  · exact kg 0
  · exact jg 0
  · exact re m.a
  · exact re m.b
  · exact re m.lam
  · exact re r.K₀
  · exact re (r.p₂ 0)
  · exact re (r.p₂ 1)
  · exact re (r.p₂ 2)
  · exact re (r.m₂ 0)
  · exact re (r.m₂ 1)
  · exact re (r.m₂ 2)
  · exact re (r.f₃ 0)
  · exact re (r.f₃ 1)
  · exact re (r.f₃ 2)
  · exact re (r.f₃ 3)
  · exact re r.n₂
  · exact kg 1
  · exact kg 2
  · exact kg 3
  · exact kg 4
  · exact kg 5
  · exact kg 6
  · exact jg 1
  · exact jg 2
  · exact jg 3
  · exact jg 4
  · exact jg 5
  · exact jg 6
  · exact re r.C₂
  · exact re (r.m₃ 0)
  · exact re (r.m₃ 1)
  · exact re (r.m₃ 2)
  · exact re (r.m₃ 3)
  · exact kg 7
  · exact jg 7
  · exact re (r.f₄ 0)
  · exact re (r.f₄ 1)
  · exact re (r.f₄ 2)
  · exact re (r.f₄ 3)
  · exact re (r.f₄ 4)
  · exact wg
  · exact xg 0
  · exact xg 1
  · exact xg 2
  · exact xg 3
  · exact xg 4
  · exact xg 5
  · exact xg 6
  · exact xg 7
  · exact xg 8
  · exact xg 9
  · exact tg 0
  · exact tg 1
  · exact tg 2
  · exact tg 3
  · exact tg 4
  · exact tg 5
  · exact tg 6
  · exact tg 7
  · exact tg 8
  · exact tg 9

end QSR.Integration.Ord.AxisField.Lower.ShearGc
