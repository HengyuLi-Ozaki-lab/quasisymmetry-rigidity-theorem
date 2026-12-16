import BindingsSte
import TestSte
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat

open FastGg
variable {x T t a b l k0 p r0 v : K}

noncomputable def blind (σ : ℕ → K) (i : ℕ) := FastGg.value σ (quiet i)
theorem untouched (σ : ℕ → K) (p : Expr68) :
    FastGg.value σ (p.term .atom)=p.read σ :=
  value_term σ Term55.atom p

theorem evaluate {σ : ℕ → K} (ok : basis σ≠0)
    (f : regR.read (fun i=>FastGg.value σ (modelCoord i))=0)
    (e0 : FastGg.value σ eq0=0) (e1 : FastGg.value σ eq1=0)
    (e2 : FastGg.value σ eq2=0) :
    head0.read (blind σ)+σ 1*(head1.read (blind σ)+σ 1*(head2.read (blind σ)+
      σ 1*(FastGg.value σ eq3 + σ 1*tail4.read σ)))=0 := by
  have v := sub_eq_zero.mp (zero_spec (value_spec σ ok (.sub lhs rhs)) ok exactIdentity)
  change ((512:ℕ):K)*FastGg.value σ (regR.term modelCoord) =
    FastGg.value σ eq0*FastGg.value σ (diffT.term .atom) +
    ((σ 1)^3*(FastGg.value σ eq1*FastGg.value σ (diffA.term .atom)+
      FastGg.value σ eq2*FastGg.value σ (diffB.term .atom))+
    (FastGg.value σ (head0.term quiet)+σ 1*(FastGg.value σ (head1.term quiet)+
      σ 1*(FastGg.value σ (head2.term quiet)+σ 1*(((1:ℕ):K)*FastGg.value σ eq3+
      σ 1*FastGg.value σ (tail4.term .atom)))))) at v
  rw [value_term,f,e0,e1,e2,untouched,value_term,value_term,value_term] at v
  simp only [mul_zero,zero_mul,add_zero,zero_add,Nat.cast_one,one_mul] at v
  exact v.symm

theorem conclude (co : ConstantsIn O) (nx : x≠0) (sm : Reduces O x 0)
    (im : T∈O) (c : ∀ i, δ (blind (grid x T t a b l k0 p r0 v) i)=0)
    (nt : δ t=0) (na : δ a=0) (nb : δ b=0) (nz : a*b≠0)
    (qt : t^2-3*t-2=0) (sq : T^2=a*b/2*M x t)
    (ab : a*b^3*(17*t+10)-8=0)
    (obs : regR.read (readJet x T t a b l k0 p r0 v)=0) : False := by
  let σ := grid x T t a b l k0 p r0 v
  have ib : ∀ i, σ i∈O := by
    intro i
    by_cases z : i=1 ∨ i=3
    · rcases z with z|z
      · subst i;exact as_member sm
      · subst i;exact im
    have y := c_mem co (c i)
    unfold blind quiet at y
    rw [if_neg z] at y
    exact y
  have eq := evaluate (σ:=σ) (show (1:K)*1≠0 from mul_ne_zero one_ne_zero one_ne_zero)
    (by rw [show (fun i=>FastGg.value σ (modelCoord i))=readJet x T t a b l k0 p r0 v
      from funext jetAt];exact obs)
    (by unfold σ;rw [item0];exact sub_eq_zero.mpr sq)
    (by unfold σ;rw [item1];exact qt)
    (by unfold σ;rw [item2];exact ab)
  have d : δ (FastGg.value σ eq3)=0 := by
    unfold σ
    rw [item3]
    simp only [map_add,map_neg,Derivation.leibniz,Derivation.leibniz_pow,nt,na,nb,d₂ 144743,
      d₂ 81286,smul_zero,zero_add,neg_zero]
  have hit := cubic co sm nx (readConst c head0) (readConst c head1) (readConst c head2)
    d (readIntegral co ib tail4) eq
  unfold σ at hit
  rw [item3] at hit
  exact noRoot qt ((mul_eq_zero.mp hit).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul nz)) (pow_ne_zero 8 nz)))

theorem Conic.contradiction (g : Conic h x t T) (r : Remaining) (rows : FieldRows h r)
    (q : r.p₂ 1=0) : False := by
  obtain ⟨v,f⟩ := g.realized r rows q
  obtain ⟨_,O,co,sm⟩ := finite_fibre g.tx 0
  rw [map_zero,sub_zero] at sm
  have it := c_mem co g.dt
  have i := as_member sm
  have im : T∈O := by
    apply square
    rw [g.et,div_eq_mul_inv]
    exact prod (prod (c_mem co (qzero h)) (reciprocal co 2))
      (dif (dif (sum (minus (pwr i)) (prod (dif (numeral co 4) (prod (numeral co 2) it)) i))
        it) (numeral co 2))
  refine conclude co g.nx sm im ?_ g.dt (realD m.a) (realD m.b) (nz h)
    g.qt g.et g.relation f
  intro i
  unfold blind quiet
  split
  · exact Derivation.map_natCast δ 1
  change δ (grid x T t (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) (realInclusion v) i)=0
  unfold grid
  split_ifs <;> first | tauto | exact g.dt | exact realD _ | exact Derivation.map_one_eq_zero δ

theorem exclude {r : Remaining} (rows : FieldRows h r) (ends : EndsW0j h)
    (tk : Transcendental ℂ (k h)) (ty : Transcendental ℂ (mass h))
    (pole : AllStrong h) (f : MildAt h) : False := by
  obtain ⟨_,_,g⟩ := conic rows ends pole f tk ty
  obtain ⟨O,co,out⟩ := place_over_field ℂ tk
  have e := pole O co out
  have q : r.p₂ 1=0 := (physical_end r rows ends co out e.2.1 e.2.2).2.1.1.1
  exact g.contradiction r rows q

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
