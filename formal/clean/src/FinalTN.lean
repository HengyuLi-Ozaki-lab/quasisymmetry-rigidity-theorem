import ShearTN
import ResolveTM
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


open Bound0y

structure Profile (h : Ready u m) (r : Remaining) (c t : ℝ) : Prop where
  nc : c≠0
  tagX : Label (c:ℂ) (tag m r:ℂ)
  data : CommonTK.Labels m r
  q : r.p₂ 1=0
  rel : m.a*r.f₃ 1-3*m.a*r.m₂ 1-m.b*r.f₃ 3=0
  cost : Cost m.a m.b m.lam t (c:ℂ)
  speed : δ (U₀ h)= -2*mass h
  law : (δ (U₀ h))^2=4*(U₀ h)^3/realInclusion c-4*q68 h*(U₀ h)^2+
    2*realInclusion m.a*(realInclusion m.lam-2*realInclusion t)*U₀ h-4*(realInclusion m.a)^2
  turn_t : torque h=realInclusion t+realInclusion m.a/U₀ h
  band : valBand (c*(m.a*m.b)) m.a m.b m.lam (r.p₂ 0) (r.p₂ 2) c
    0 (m.a*m.b) (-2*(m.a*m.b)) t 0 0=0

theorem at_zero (s : Site h r O χ) (g : gamma m r χ=0) :
    valBand (χ.re*(m.a*m.b)) m.a m.b m.lam (r.p₂ 0) (r.p₂ 2) χ.re
      0 (m.a*m.b) (-2*(m.a*m.b)) (beta m r χ) 0 0=0 := by
  have nc := (site_real s).2
  have nk : χ.re+24≠0 := by
    rcases s.lab with ⟨x,_⟩|⟨x,_⟩ <;> rw [x] <;> norm_num
  unfold gamma gamma0 at g
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp g).resolve_right
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) m.a_ne) nc) nk))

theorem profile (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h=L h 3) (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (co : ConstantsIn O) (out : k h∉O)
    (data : CommonTK.Labels m r) (pr : Uniform h r χ) :
    Profile h r χ.re (beta m r χ) := by
  have s := pr O co out
  obtain ⟨d,j,b,f⟩ := constants r rows closed rank pr s
  have nc := (site_real s).2
  obtain ⟨g,law⟩ := center_law co out nc b f
  rw [g] at f
  obtain ⟨z,t⟩ := beta_identity s rows out law f
  refine ⟨nc,by rw [s.lab.real];exact s.lab,data,s.q,s.rel,by
      rw [s.lab.real];exact s.cost rows g,law,?_,t,at_zero s g⟩
  have J := congrArg realInclusion z
  simp only [map_mul,map_sub,map_ofNat] at J
  rw [law]
  have p := shape f
  rw [map_zero,zero_add] at p
  linear_combination 4*p+2*U₀ h*J

theorem from_poles (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) (closed : intrinsic h=L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h)≤1) (q : Label χ (tag m r:ℂ))
    (all : ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → W h∉O)
    (co : ConstantsIn O) (out : k h∉O) :
    Profile h r χ.re (beta m r χ) := by
  have iw := all O co out
  have ix := CommonTJ.bounded r rows ends modes closed rank co out iw
  exact profile r rows closed rank co out (CommonTK.labels r rows ends co out iw ix).2
    (uniform_of_common r rows ends modes closed rank q all)

end CommonTN
end QSR.Integration.Ord.AxisField.Lower
