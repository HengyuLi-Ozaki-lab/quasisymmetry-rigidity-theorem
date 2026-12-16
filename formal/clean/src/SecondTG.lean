import SamplesTG
import TopRTG
import TopHTG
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
namespace CommonTG
open FaceZ





open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


variable {V' S M : K} {a b q t κ : ResidueField O} {i : ℂ}

theorem Place.top (p : Place h O) (r : Remaining) (rows : FieldRows h r)
    (g : Clock h O E) (vk : Reduces O (k h) κ)
    (nx : X h≠0) (sis : Reduces O (X h)⁻¹ 0)
    (dx : Reduces O (E*δ (X h)/X h) d)
    (hi : i^2= -1) (mm : M∈intrinsic h) (nm : M≠0)
    (sm : Reduces O (M/X h) 0) (dm : Reduces O (E*δ M/M) y)
    (tv : Reduces O (shift h i/M) t) (sq : Reduces O (E/M) q) :
    -4*putConstant p.co i*(d+y)*(d+y-1)*t+d*q*κ^2=0 ∧
    putConstant p.co i*d*(d-1)*q*κ^2+4*(d-y)*(d+y-1)*(d+y-2)*t=0 := by
  letI : CharZero (ResidueField O) := p.co.characteristic
  have vx : Reduces O (X h/X h) 1 := by rw [div_self nx];exact Reduces.one O
  obtain ⟨ρ,z⟩ := (p.shifted r i).sample g (frame_x h) (shiftMem h i).2.1 (frame_x h)
    nx mm nm sis (p.slow g).1 dx dm vx tv sm sq
  have tR := centered r hi (actualR r rows) stepTopR
  have tH := centered r hi (actualH r rows) stepTopH
  have f := formulaTopR ρ (verify g.co z.project_at (normalize E nx nm tR sizeTopR) codeTopR)
  have l := formulaTopH ρ (verify g.co z.project_at (normalize E nx nm tH sizeTopH) codeTopH)
  have e0 : ρ 0=κ := z.lead0.unique vk
  have ea : ρ 2=putConstant p.co (m.a:ℂ) := z.lead2.unique (p.co.specialize _)
  have ei : ρ 30=putConstant p.co i := z.lead30.unique (p.co.specialize _)
  have na : ρ 2 ≠ 0 := by
    rw [ea]
    exact (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  rw [z.x,z.t,z.l,z.m,z.u,z.q,e0,ei,one_mul,mul_zero,add_zero] at f
  rw [z.x,z.t,z.l,z.m,z.q,e0,ei,mul_one] at l
  exact ⟨(mul_eq_zero.mp f).resolve_left (mul_ne_zero (by norm_num) na),
    (mul_eq_zero.mp l).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ na))⟩

end CommonTG
end QSR.Integration.Ord.AxisField.Lower
