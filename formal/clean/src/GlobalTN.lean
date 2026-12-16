import FiniteTN
import FinalTJ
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

def Uniform (h : Ready u m) (r : Remaining) (χ : ℂ) : Prop :=
  ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → Site h r O χ

theorem constants (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h=L h 3) (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (pr : Uniform h r χ) (s : Site h r O χ) :
    ∃ d j : ℝ, balance h χ.re (gamma m r χ)=realInclusion d ∧
      energy h χ.re (gamma m r χ)=realInclusion j := by
  have nt : tag m r≠74/19 ∧ tag m r≠0 := by
    have z : (tag m r:ℂ)≠74/19 ∧ (tag m r:ℂ)≠0 := by
      rcases s.lab with ⟨_,z⟩|⟨_,z⟩ <;> rw [z] <;> norm_num
    exact ⟨fun a => z.1 (by rw [a];push_cast;rfl), fun b => z.2 (by rw [b];norm_num)⟩
  have reg (V : ValuationSubring K) (co : ConstantsIn V) :
      balance h χ.re (gamma m r χ)∈V ∧ energy h χ.re (gamma m r χ)∈V := by
    by_cases ik : k h∈V
    · obtain ⟨f,y,z⟩ := finite r rows closed rank nt.1 nt.2 co ik
      exact finite_invariants co ik f y z _ _
    have t := pr V co ik
    exact ⟨local_balance t rows,local_energy t rows ik⟩
  have g := reality h χ.re (gamma m r χ)
  obtain ⟨d,q⟩ := Spectrum0x.real_of_regular g.1 (fun V co => (reg V co).1)
  obtain ⟨j,z⟩ := Spectrum0x.real_of_regular g.2 (fun V co => (reg V co).2)
  exact ⟨d,j,q,z⟩

theorem align {χ x t v : ℂ} (z : Label χ v) (q : Chart x t v) :
    x=χ ∧ t=0 := by
  rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases q with ⟨rfl,rfl,p⟩|⟨rfl,rfl,p⟩|⟨rfl,_,p⟩ <;> norm_num at p ⊢

theorem at_pole (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (q : Label χ (tag m r:ℂ)) (co : ConstantsIn O)
    (ik : k h∉O) (iw : W h∉O) (ix : X h/k h∈O) :
    Site h r O χ := by
  obtain ⟨x,t,f⟩ := scene r rows ends co ik iw ix
  obtain ⟨rfl,rfl⟩ := align q f.law
  exact site f rows (CommonTK.labels r rows ends co ik iw ix).1

theorem uniform_of_common (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) (closed : intrinsic h=L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h)≤1) (q : Label χ (tag m r:ℂ))
    (all : ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → W h∉O) :
    Uniform h r χ := by
  intro O co ik
  have iw := all O co ik
  exact at_pole r rows ends q co ik iw (CommonTJ.bounded r rows ends modes closed rank co ik iw)

theorem shape (f : energy h c g=realInclusion j) :
    (mass h)^2=(U₀ h)^3/realInclusion c-(realInclusion g+q68 h)*(U₀ h)^2+
      realInclusion j*U₀ h-(realInclusion m.a)^2 := by
  have nk : U₀ h≠0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))
  have e : Z₀ h*U₀ h=(mass h)^2+(realInclusion m.a)^2 := div_mul_cancel₀ _ nk
  unfold energy at f
  linear_combination U₀ h*f-e

end CommonTN
end QSR.Integration.Ord.AxisField.Lower
