import LocalTN
import Final0aj
import FinalTG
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

theorem finite (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h = L h 3) (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (nt : tag m r≠74/19) (nz : tag m r≠0)
    (co : ConstantsIn O) (ik : k h∈O) :
    δ (U₀ h)∈O ∧ mass h∈O ∧ Z₀ h∈O := by
  obtain ⟨_,gen⟩ := generator h closed
  obtain ⟨κ,red⟩ := EqualAD.datum _ ik
  by_cases t : κ=0
  · rw [t] at red
    obtain ⟨y,f⟩ := Small0af.finite_zero gen rank r rows co red
    refine ⟨f,y,(Double0aj.finite_regular gen rank r rows co red).resolve_right ?_⟩
    intro p
    exact nz p.2.2
  have y : mass h∈O := by
    by_contra out
    have p := ShearGb.unit_clock gen rank r rows co out red t
    obtain ⟨i,ι,f⟩ := ShearGd.origin r rows p
    obtain ⟨v,hv,_,_,e,eq⟩ := ShearGd.endpoint r rows f
    exact nt e
  refine ⟨(CommonTG.atUnit r rows closed rank co red t y).2.2,y,?_⟩
  have ki : (k h)⁻¹∈O := by simpa only [one_div] using as_member ((Reduces.one O).div red t)
  have ia : realInclusion m.a∈O := co _
  rw [Z₀,K₀,U₀,div_eq_mul_inv,←inv_pow]
  exact O.toSubring.mul_mem (O.toSubring.add_mem (O.pow_mem y 2) (O.pow_mem ia 2))
    (O.pow_mem ki 2)

theorem finite_invariants (co : ConstantsIn O) (ik : k h∈O)
    (f : δ (U₀ h)∈O) (y : mass h∈O) (z : Z₀ h∈O) (c g : ℝ) :
    balance h c g∈O ∧ energy h c g∈O := by
  have C : realInclusion c∈O := co _
  have G : realInclusion g∈O := co _
  have Q : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have I : (realInclusion c)⁻¹∈O := by
    change (algebraMap ℂ K (c:ℂ))⁻¹∈O
    rw [←map_inv₀]
    exact co _
  have U : U₀ h∈O := O.pow_mem ik 2
  have four : (4:K)∈O := natCast_mem O.toSubring 4
  have two : (2:K)∈O := natCast_mem O.toSubring 2
  rw [energy,div_eq_mul_inv]
  exact ⟨O.toSubring.sub_mem (O.pow_mem
    (O.toSubring.add_mem f (O.toSubring.mul_mem two y)) 2)
    (O.toSubring.mul_mem (O.toSubring.mul_mem (O.toSubring.mul_mem four C) (O.pow_mem G 2)) U),
    O.toSubring.add_mem (O.toSubring.sub_mem z (O.toSubring.mul_mem (O.pow_mem U 2) I))
    (O.toSubring.mul_mem (O.toSubring.add_mem G Q) U)⟩

theorem reality (h : Ready u m) (c g : ℝ) :
    conjugateK (balance h c g)=balance h c g ∧
    conjugateK (energy h c g)=energy h c g := by
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  have rw := (realCoords0h h).2
  have ra : conjugateK (q68 h)=q68 h := by
    unfold q68
    rw [map_mul,conjugateK_constant,conjugateK_constant,Complex.conj_ofReal,Complex.conj_ofReal]
  simp only [energy,balance,ra,conjR0h,Z₀,K₀,U₀,mass,map_div₀,map_add,map_sub,
    map_mul,map_pow,map_ofNat,conjugateK_delta,rk,rw,conjugateK_constant,Complex.conj_ofReal,
    and_self]

end CommonTN
end QSR.Integration.Ord.AxisField.Lower
