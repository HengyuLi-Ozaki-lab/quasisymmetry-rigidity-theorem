import BoxTA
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
namespace CommonTA
open FaceZ





variable {s t η : K} {q : Bool} {R : ResidueField O}
theorem derivative (g : ClockW0j h O η R) {z : K} (mz : z∈intrinsic h)
    (d : s*t^grad q=η) (a : ℕ) (v : s^1*t^a*z∈O) (n : ℕ) :
    s^(1+n)*t^(a+grad q*n)*δ^[n] z∈O := by
  induction n with
  | zero => simpa only [mul_zero,add_zero] using v
  | succ n ih =>
    have mt : δ^[n] z ∈ intrinsic h := by
      clear ih
      induction n with
      | zero => exact mz
      | succ j ht => rw [Function.iterate_succ_apply'];exact intrinsic_stable h _ ht
    rw [Function.iterate_succ_apply']
    by_cases z0 : δ^[n] z=0
    · rw [z0,map_zero,mul_zero];exact O.zero_mem
    have r := O.toSubring.mul_mem ih (g.log _ mt)
    convert r using 1
    rw [←d,Nat.mul_succ,Nat.add_succ,←Nat.add_assoc a,pow_succ,pow_add _ (a+grad q*n)]
    field_simp
    <;> ring

theorem physical (r : Remaining) (g : ClockW0j h O η R)
    (mw : η*W h∈O)
    (sm : Reduces O s 0) (tm : t∈O) (ts : t≠0)
    (dk : s*t^center q*k h=1) (dx : s*t^grad q=η) (tz : s*t*torque h∈O) :
    Box O s t q (symbolW0q h r) := by
  have ia : (realInclusion m.a)⁻¹ ∈ O := by simpa only [map_inv₀] using g.co ((m.a:ℂ)⁻¹)
  have na : algebraMap ℂ K (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have sn := left_ne_zero_of_mul (left_ne_zero_of_mul (dk.symm ▸ one_ne_zero : s*t^center q*k h ≠ 0))
  refine ⟨g.co,sm,tm,?_,mul_ne_zero (mul_ne_zero sn (pow_ne_zero _ ts)) (basis_ne h r),?_⟩
  · change (s*t^center q*(k h*realInclusion m.a))⁻¹∈O
    rw [←mul_assoc,dk,one_mul]
    exact ia
  have km : s^1*t^center q*k h∈O := by rw [pow_one,dk];exact O.one_mem
  have jm : s^1*t^grad q*j h∈O := by
    rw [pow_one,dx]
    rw [shear,mul_left_comm] at mw
    have z := O.toSubring.mul_mem ia mw
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ * (_*(η*j h)) ∈ O.toSubring at z
    rw [inv_mul_cancel_left₀ na] at z
    exact z
  have kg := derivative (z:=k h) g (intrinsic_jets h 0).1 dx _ km
  have jg := derivative (z:=j h) g (intrinsic_jets h 0).2 dx _ jm
  have wg : s^1*t^grad q*W h∈O := by rw [pow_one,dx];exact mw
  have re (x : ℝ) : s^0*t^0*realInclusion x∈O := by
    rw [pow_zero,pow_zero,one_mul,one_mul];exact g.co (x:ℂ)
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have xg := derivative (z:=X h) g (l (first_coords h).2.2.2) dx (grad q)
    (by rw [pow_one,dx,g.one];exact O.one_mem)
  have tg := derivative (z:=torque h) g (torsion_mem h) dx 1 (by rw [pow_one,pow_one];exact tz)
  intro i hi
  interval_cases i
  · exact km
  · exact jm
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

end CommonTA
end QSR.Integration.Ord.AxisField.Lower
