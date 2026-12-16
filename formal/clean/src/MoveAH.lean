import WitnessCubicI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShiftedAH
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

theorem move {va vb vlam vw vt vr5 vr6 vr7 vr8 vp vf vj vs vz vz1 vz2 vz3 : K} {ca cb clam cw ct cr5 cr6 cr7 cr8 cp cf cj cs cz cz1 cz2 cz3 : ResidueField O}
    (ha : Reduces O va ca)
    (hb : Reduces O vb cb)
    (hlam : Reduces O vlam clam)
    (hw : Reduces O vw cw)
    (ht : Reduces O vt ct)
    (hr5 : Reduces O vr5 cr5)
    (hr6 : Reduces O vr6 cr6)
    (hr7 : Reduces O vr7 cr7)
    (hr8 : Reduces O vr8 cr8)
    (hp : Reduces O vp cp)
    (hf : Reduces O vf cf)
    (hj : Reduces O vj cj)
    (hs : Reduces O vs cs)
    (hz : Reduces O vz cz)
    (hz1 : Reduces O vz1 cz1)
    (hz2 : Reduces O vz2 cz2)
    (hz3 : Reduces O vz3 cz3) :
    Reduces O (coefficientP2j va vb vlam vw vt vr5 vr6 vr7 vr8 vp vf vj vs vz vz1 vz2 vz3)
      (coefficientP2j ca cb clam cw ct cr5 cr6 cr7 cr8 cp cf cj cs cz cz1 cz2 cz3) ∧
    Reduces O (coefficientH2j va vb vlam vw vt vr5 vr6 vr7 vr8 vp vf vj vs vz vz1 vz2 vz3)
      (coefficientH2j ca cb clam cw ct cr5 cr6 cr7 cr8 cp cf cj cs cz cz1 cz2 cz3) ∧
    Reduces O (coefficientG2j va vb vlam vw vt vr5 vr6 vr7 vr8 vp vf vj vs vz vz1 vz2 vz3)
      (coefficientG2j ca cb clam cw ct cr5 cr6 cr7 cr8 cp cf cj cs cz cz1 cz2 cz3) := by
  obtain ⟨ua,ea,ga⟩ := ha
  change O.subtype ua = _ at ea
  obtain ⟨ub,eb,gb⟩ := hb
  change O.subtype ub = _ at eb
  obtain ⟨ulam,elam,glam⟩ := hlam
  change O.subtype ulam = _ at elam
  obtain ⟨uw,ew,gw⟩ := hw
  change O.subtype uw = _ at ew
  obtain ⟨ut,et,gt⟩ := ht
  change O.subtype ut = _ at et
  obtain ⟨ur5,er5,gr5⟩ := hr5
  change O.subtype ur5 = _ at er5
  obtain ⟨ur6,er6,gr6⟩ := hr6
  change O.subtype ur6 = _ at er6
  obtain ⟨ur7,er7,gr7⟩ := hr7
  change O.subtype ur7 = _ at er7
  obtain ⟨ur8,er8,gr8⟩ := hr8
  change O.subtype ur8 = _ at er8
  obtain ⟨up,ep,gp⟩ := hp
  change O.subtype up = _ at ep
  obtain ⟨uf,ef,gf⟩ := hf
  change O.subtype uf = _ at ef
  obtain ⟨uj,ej,gj⟩ := hj
  change O.subtype uj = _ at ej
  obtain ⟨us,es,gs⟩ := hs
  change O.subtype us = _ at es
  obtain ⟨uz,ez,gz⟩ := hz
  change O.subtype uz = _ at ez
  obtain ⟨uz1,ez1,gz1⟩ := hz1
  change O.subtype uz1 = _ at ez1
  obtain ⟨uz2,ez2,gz2⟩ := hz2
  change O.subtype uz2 = _ at ez2
  obtain ⟨uz3,ez3,gz3⟩ := hz3
  change O.subtype uz3 = _ at ez3
  refine ⟨?_,?_,?_⟩
  · refine ⟨coefficientP2j ua ub ulam uw ut ur5 ur6 ur7 ur8 up uf uj us uz uz1 uz2 uz3,?_,?_⟩
    · change O.subtype (coefficientP2j ua ub ulam uw ut ur5 ur6 ur7 ur8 up uf uj us uz uz1 uz2 uz3) = _
      simp only [coefficientP2j,map_add,map_mul,map_neg,map_pow,map_ofNat,ea,eb,elam,ew,et,er5,er6,er7,er8,ep,ef,ej,es,ez,ez1,ez2,ez3]
    · simp only [coefficientP2j,map_add,map_mul,map_neg,map_pow,map_ofNat,ga,gb,glam,gw,gt,gr5,gr6,gr7,gr8,gp,gf,gj,gs,gz,gz1,gz2,gz3]
  · refine ⟨coefficientH2j ua ub ulam uw ut ur5 ur6 ur7 ur8 up uf uj us uz uz1 uz2 uz3,?_,?_⟩
    · change O.subtype (coefficientH2j ua ub ulam uw ut ur5 ur6 ur7 ur8 up uf uj us uz uz1 uz2 uz3) = _
      simp only [coefficientH2j,map_add,map_mul,map_neg,map_pow,map_ofNat,ea,eb,elam,ew,et,er5,er6,er7,er8,ep,ef,ej,es,ez,ez1,ez2,ez3]
    · simp only [coefficientH2j,map_add,map_mul,map_neg,map_pow,map_ofNat,ga,gb,glam,gw,gt,gr5,gr6,gr7,gr8,gp,gf,gj,gs,gz,gz1,gz2,gz3]
  · refine ⟨coefficientG2j ua ub ulam uw ut ur5 ur6 ur7 ur8 up uf uj us uz uz1 uz2 uz3,?_,?_⟩
    · change O.subtype (coefficientG2j ua ub ulam uw ut ur5 ur6 ur7 ur8 up uf uj us uz uz1 uz2 uz3) = _
      simp only [coefficientG2j,map_add,map_mul,map_neg,map_pow,map_ofNat,ea,eb,elam,ew,et,er5,er6,er7,er8,ep,ef,ej,es,ez,ez1,ez2,ez3]
    · simp only [coefficientG2j,map_add,map_mul,map_neg,map_pow,map_ofNat,ga,gb,glam,gw,gt,gr5,gr6,gr7,gr8,gp,gf,gj,gs,gz,gz1,gz2,gz3]
end QSR.Integration.Ord.AxisField.Lower.ShiftedAH
