import PairsTO
import PeriodTO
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
namespace CommonTO
open FaceZ





open Time0s Time0t CommonTM CommonTN Bound0y EndW0r

variable {t c : ℝ} {χ : ℂ} {r : Remaining}

theorem label0 (u : Profile h r (-9) t) :
    tag m r=52/9 ∧ CommonTD.H2 m r= -320/27 := by
  have q := u.tagX
  have v := u.data
  rcases q with ⟨_,q⟩|⟨w,_⟩
  · have z : tag m r=52/9 := by apply Complex.ofReal_injective;push_cast;exact q
    rcases v with p|⟨e,_⟩|⟨e,_⟩
    · exact p
    · rw [z] at e;norm_num at e
    · rw [z] at e;norm_num at e
  norm_num at w

theorem label1 (u : Profile h r (583/5) t) :
    tag m r= -7796/583 ∧ CommonTD.H2 m r= -3842240/339889 := by
  have q := u.tagX
  have v := u.data
  rcases q with ⟨w,_⟩|⟨_,q⟩
  · norm_num at w
  have z : tag m r= -7796/583 := by apply Complex.ofReal_injective;push_cast;exact q
  rcases v with ⟨e,_⟩|p|⟨e,_⟩
  · rw [z] at e;norm_num at e
  · exact p
  rw [z] at e
  norm_num at e

theorem contradictions (u : Profile h r c t) (rows : FieldRows h r)
    (co : ConstantsIn O) (out : k h∉O) (iw : W h∉O) : False := by
  have nw : W h≠0 := by intro w;apply iw;rw [w];exact O.zero_mem
  have s := sheet u nw
  have r3 := readR3 s rows u.q u.rel co out
  have h6 := readH6 s rows u.q u.rel co out
  have b := u.band
  have p := CommonTD.xcoef m r
  have k := CommonTD.hcoef m r
  rw [u.q] at k
  rcases u.cost with ⟨q,v⟩|⟨q,v⟩
  · have z : c= -9 := by apply Complex.ofReal_injective;push_cast;exact q
    subst c
    obtain ⟨e,f⟩ := label0 u
    rw [e] at p
    rw [e,f] at k
    obtain ⟨g1,g2⟩ := pair0 m.a_ne p k b r3 h6
    exact neg_case m.laws.elliptic g1 (by simpa only [mul_assoc] using v) g2
  have z : c=583/5 := by apply Complex.ofReal_injective;push_cast;exact q
  subst c
  obtain ⟨e,f⟩ := label1 u
  rw [e] at p
  rw [e,f] at k
  obtain ⟨g1,g2⟩ := pair1 m.a_ne p k b r3 h6
  exact no_positive u co out (pos_case m.laws.elliptic g1 (by simpa only [mul_assoc] using v) g2)

theorem no_common (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (modes : Fast0w.Modes h r) (closed : intrinsic h=L h 3)
    (rank : Algebra.trdeg ℂ (intrinsic h)≤1) (q : Label χ (tag m r:ℂ))
    (all : ∀ O : ValuationSubring K, ConstantsIn O → k h∉O → W h∉O)
    (co : ConstantsIn O) (out : k h∉O) : False :=
  contradictions (from_poles r rows ends modes closed rank q all co out)
    rows co out (all O co out)

end CommonTO
end QSR.Integration.Ord.AxisField.Lower
