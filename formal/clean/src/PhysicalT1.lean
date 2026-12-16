import SoundT1
import PlanT1
import FinalW0q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
namespace PackT
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

theorem physicalT1 (r : Remaining) (rows : FieldRows h r)
    (g : MovingW0j h O (X h)⁻¹ 1) (ok : X h/k h∈O) :
    Scaled O (X h)⁻¹ (symbolW0q h r) := by
  obtain ⟨ek,ik,mw,t,_⟩ := weightsN1s r rows g ok
  let e := (X h)⁻¹
  have ia : (realInclusion m.a)⁻¹ ∈ O := by simpa only [map_inv₀] using g.co ((m.a:ℂ)⁻¹)
  have na : algebraMap ℂ K (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  refine ⟨g.co,as_member g.te,?_,mul_ne_zero g.ne (basis_ne h r),?_⟩
  · change (e*(k h*realInclusion m.a))⁻¹∈O
    rw [←mul_assoc,mul_inv_rev]
    exact O.toSubring.mul_mem ia ik
  have kg (n : ℕ) : e^(n+1)*δ^[n] (k h)∈O := by
    rw [pow_succ']
    exact growN1s g (intrinsic_jets h 0).1 ek n
  have jg (n : ℕ) : e^n*δ^[n] (j h)∈O := by
    rw [shear] at mw
    have j0 := O.toSubring.mul_mem ia mw
    change (algebraMap ℂ K (m.a:ℂ))⁻¹ * (_*j h) ∈ O.toSubring at j0
    rw [inv_mul_cancel_left₀ na] at j0
    have u := growN1s g (intrinsic_jets h 0).2 (t:=1) (by rw [one_mul]; exact j0) n
    rwa [one_mul] at u
  have wg : e^(0:ℕ)*W h∈O := by rw [pow_zero,one_mul]; exact mw
  have re (x : ℝ) : e^(0:ℕ)*realInclusion x∈O := by rw [pow_zero,one_mul]; exact g.co (x:ℂ)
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
  · exact (t 0).1
  · exact (t 1).1
  · exact (t 2).1
  · exact (t 3).1
  · exact (t 4).1
  · exact (t 5).1
  · exact (t 6).1
  · exact (t 7).1
  · exact (t 8).1
  · exact (t 9).1
  · exact (t 0).2
  · exact (t 1).2
  · exact (t 2).2
  · exact (t 3).2
  · exact (t 4).2
  · exact (t 5).2
  · exact (t 6).2
  · exact (t 7).2
  · exact (t 8).2
  · exact (t 9).2

theorem vanishedT1 (r : Remaining) (rows : FieldRows h r) (i : ℕ) :
    readW0q h r (equationsT1 i) = 0 := by
  by_cases n : i<10
  · obtain ⟨a,b,c,d,e,f,g,l,o,p⟩ := vanishW0q h r rows
    interval_cases i
    · exact a
    · exact e
    · exact d
    · exact c
    · exact b
    · exact p
    · exact f
    · exact g
    · exact l
    · exact o
  · have e : equationsT1 i = .lit 0 := by
      unfold equationsT1
      split_ifs <;> first | rfl | omega
    rw [e]
    exact Nat.cast_zero

end PackT
end QSR.Integration.Ord.AxisField.Lower
