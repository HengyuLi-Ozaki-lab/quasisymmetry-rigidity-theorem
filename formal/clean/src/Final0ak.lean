import Subst0ak
import Reader0ak
import Bundle0ak
import Physical0ak
import Final0aj

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Four0ak
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah Double0aj
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}
open Time0t
variable {f y C : ResidueField O}

theorem incompatible (r : Remaining) (rows : FieldRows h r) (d : Flow h O f y)
    (g : Level h O s i (s^3) ι (1/2) 3 C 1 3)
    (van : m.lam=0 ∧ r.p₂ 1=0)
    (xi : 4*r.p₂ 0-2*m.b*r.p₂ 2/m.a-m.b*m.lam=0) (matchC : 21*(ι*C)=label g.co m.a) :
    False := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have t := g.table r (fun _ => van)
  have ctx : Live h O r s (s^3) (s*ShearGd.Z h i) i (g.data r) :=
    ⟨g.toRotation,van.1,t,g.ri⟩
  have small := source_bound d g.toSample r rows van
  have triple : Read h O r s (s^3) (s*ShearGd.Z h i) i (g.data r) whole :=
    (packet_add (packet_add (packet_add (packet_test ctx test0) (packet_test ctx test1)) (packet_add (packet_test ctx test2) (packet_test ctx test3))) (packet_add (packet_add (packet_test ctx test4) (packet_test ctx test5)) (packet_add (packet_test ctx test6) (packet_test ctx test7))))
  have x := packet_close ctx complete triple small
  have c : 2*m.a*r.p₂ 0 - m.b*r.p₂ 2=0 := by
    have na := m.a_ne
    rw [van.1,mul_zero,sub_zero] at xi
    field_simp at xi
    linear_combination 1/2*xi
  have e : 2*(m.a:ℂ)*(r.p₂ 0:ℂ)-(m.b:ℂ)*(r.p₂ 2:ℂ)=0 := by exact_mod_cast c
  have h0 := congrArg (putConstant g.co) e
  rw [map_sub,map_mul,map_mul,map_mul,map_ofNat,map_zero] at h0
  have bp : model (records (label g.co m.a) (label g.co m.b) (label g.co m.lam)
      (label g.co r.K₀) (label g.co (r.p₂ 0)) (label g.co (r.p₂ 1))
      (label g.co (r.p₂ 2)) 3 (1/2) C 1 ι)=0 := by
    unfold Level.data at x
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using x
  exact contradictionF g.toSample.na h0 matchC bp

theorem finite_regular {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O) (ik : Reduces O (k h) 0) :
    Z₀ h∈O := by
  by_contra bad
  obtain ⟨l,q,xi,s,i,ι,C,g,hc⟩ := reduced_exception gen rank r rows co ik bad
  obtain ⟨f,y,d,_⟩ := incoming gen rank r rows co ik
  exact incompatible r rows d g ⟨l,q⟩ xi hc

end QSR.Integration.Ord.AxisField.Lower.Four0ak
