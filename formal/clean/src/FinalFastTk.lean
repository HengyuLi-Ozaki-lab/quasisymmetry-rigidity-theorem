import GainTk
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.LinearTk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {r : Remaining} {w t : ℂ}

open FractionTj
noncomputable def eta (m : Mark Ω B Ψ) (r : Remaining) : ℝ := (1-gain m r)/2

structure First (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (w t S U V₀ : ℂ) : Prop where
  site : FreeTb h r O w t
  ts : t^2=(tcE m r:ℂ)
  sh : S= -2*(m.a:ℂ)*t/w
  law : U*w=(m.a:ℂ)*t*(gain m r:ℂ)
  ric : 2*V₀*w^2=m.lam*w^2-4*(m.a:ℂ)*t^2-2*U*t*w
  sw : k h^2*(W h-c w-c S*(k h)⁻¹)∈O
  sx : k h^2*(X h-c w-c U*(k h)⁻¹)∈O
  st : k h^2*(torque h/k h-c t-c V₀*(k h)⁻¹)∈O

theorem initial (s : FreeTb h r O w t) (rows : FieldRows h r) (q : r.p₂ 1=0)
    (b : OrderTwo h O) : ∃ S U V₀, First h r O w t S U V₀ := by
  obtain ⟨c₀,hd⟩ := clock s
  have sm := s.control rows
  obtain ⟨g,e,z,d,M⟩ := s.tangent.full s.shear (one_mul _).symm sm
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw := l (first_coords h).2.1
  have mx := l (first_coords h).2.2.2
  have mt := div_mem (torsion_mem h) (show k h∈intrinsic h from (intrinsic_jets h 0).1)
  have dw := align s c₀ mw s.st.base.shear (b.1 1 (by decide)) g.sw M
  have dx := align s c₀ mx s.st.rx (b.2.1 1 (by decide)) g.vx M
  have dt := align s c₀ mt s.st.rt (b.2.2 1 (by decide)) g.vt M
  exact ⟨g.S,g.U,g.T,s,FractionTj.square s rows,z,projected s rows q g e z d M,
    s.riccati g M sm,
    second s c₀ mw s.st.base.shear dw (b.1 2 (by decide)),
    second s c₀ mx s.st.rx dx (b.2.1 2 (by decide)),
    second s c₀ mt s.st.rt dt (b.2.2 2 (by decide))⟩

end QSR.Integration.Ord.AxisField.Lower.LinearTk
