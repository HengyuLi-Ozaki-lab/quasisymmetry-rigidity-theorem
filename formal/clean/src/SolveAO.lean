import DerAO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

variable {p z E y M U Y T W L J : K}

theorem solve (co : ConstantsIn O)
    (hz : z∈O) (hp : Near O η p (-2)) (hy : Near O η y 0)
    (hm : Near O η (eqM2g p z E M/η) (mu z T W L))
    (hd : Near O η (md p z E y M U/η) (dm z T W L))
    (hh : Near O η (rawH p z E y Y M U/η) (MixedAK.h0 z T W L))
    (hb : Near O η (rawG p z E y Y M U/η) (MixedAK.b0 z T W L J)) :
    Near O η (eqQ2g p z E y Y/η) (qu z T) ∧
    Near O η (eqB2g p z E y/η) (bu z T W L J) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have c := Near.nat O η
  have z₀ := Near.same η hz
  have d2 : Reduces O 2 2 := by simpa using num O 2
  have d6 : Reduces O 6 6 := by simpa using num O 6
  have q : Near O η (eqQ2g p z E y Y/η) (qu z T) := by
    refine Near.cancel ?_ (as_member (d2.inv (by norm_num))) (by norm_num : (2:K)≠0)
    convert (hh.add hd).add ((z₀.add (c 4)).mul hm) using 1 <;>
      dsimp only [rawH,MixedAK.h0] <;> push_cast <;> ring
  have a := (((c 12).mul (hy.add ((c 2).mul (hp.pow 2)))).add ((c 78).mul hp)).sub (c 122)
  have b := ((c 6).mul hp).add (c 52)
  have j := (hd.add (((z₀.sub hp).add (c 2)).mul hm)).sub ((c 2).mul q)
  have f := (((a.mul hm).add (b.mul j)).add ((((c 6).mul z₀).add (c 56)).mul q)).sub hb
  refine ⟨q,?_⟩
  refine Near.cancel ?_ (as_member (d6.inv (by norm_num))) (by norm_num : (6:K)≠0)
  convert f using 1 <;> dsimp only [rawG,MixedAK.b0] <;> push_cast <;> ring

end QSR.Integration.Ord.AxisField.Lower.OrderAO
