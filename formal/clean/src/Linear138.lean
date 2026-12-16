import Step138
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
    {h : Ready u m} {O : ValuationSubring K} {s ρ η : K} {d : ResidueField O}
    {X V U F L Y P R J : K}

theorem linear138 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (o0 : Tiny134 O s ((((2:ℤ):K)*X)+((((1:ℤ):K)*V)+((((1:ℤ):K)*U)+((((8:ℤ):K)*Y)+((((-20:ℤ):K)*P)+(((8:ℤ):K)*R)))))))
    (hH : Tiny134 O s ((((-1:ℤ):K)*V)+((((-1:ℤ):K)*U)+((((1:ℤ):K)*F)+((((-1:ℤ):K)*L)+((((92:ℤ):K)*Y)+((((8:ℤ):K)*P)+(((-96:ℤ):K)*R))))))))
    (hG : Tiny134 O s ((((1:ℤ):K)*F)+((((1:ℤ):K)*L)+((((32:ℤ):K)*Y)+((((-12:ℤ):K)*P)+((((24:ℤ):K)*R)+(((1:ℤ):K)*J)))))))
    (dX : Step138 h O s ρ X ((((1:ℤ):K)*U)+((((-22:ℤ):K)*Y)+((((-36:ℤ):K)*P)+(((32:ℤ):K)*R)))))
    (dV : Step138 h O s ρ V ((((1:ℤ):K)*V)+((((1:ℤ):K)*F)+((((200:ℤ):K)*Y)+((((20:ℤ):K)*P)+(((304:ℤ):K)*R))))))
    (dU : Step138 h O s ρ U ((((1:ℤ):K)*U)+((((1:ℤ):K)*L)+((((-48:ℤ):K)*Y)+((((-12:ℤ):K)*P)+(((56:ℤ):K)*R))))))
    (dY : Step138 h O s ρ Y (((3:ℤ):K)*Y))
    (dP : Step138 h O s ρ P (((2:ℤ):K)*P))
    (dR : Step138 h O s ρ R (((3:ℤ):K)*R))
    (dJ : Step138 h O s ρ J (((3:ℤ):K)*J))
    (kill : Tiny134 O s P → Tiny134 O s R ∧ Tiny134 O s J) :
    Tiny134 O s X ∧ Tiny134 O s V ∧ Tiny134 O s U ∧ Tiny134 O s F ∧
    Tiny134 O s L ∧ Tiny134 O s Y ∧ Tiny134 O s P := by
  have r0 := ((dX.num (2)).add ((dV.num (1)).add ((dU.num (1)).add ((dY.num (8)).add ((dP.num (-20)).add (dR.num (8))))))).next tan nd scale o0
  have o1 : Tiny134 O s ((((1:ℤ):K)*V)+((((3:ℤ):K)*U)+((((100:ℤ):K)*Y)+((((-92:ℤ):K)*P)+((((424:ℤ):K)*R)+(((-1:ℤ):K)*J)))))) := by
    convert (r0.sub hG) using 1
    push_cast
    ring
  have r1 := ((dV.num (1)).add ((dU.num (3)).add ((dY.num (100)).add ((dP.num (-92)).add ((dR.num (424)).add (dJ.num (-1))))))).next tan nd scale o1
  have o2 : Tiny134 O s ((((2:ℤ):K)*U)+((((384:ℤ):K)*Y)+((((-168:ℤ):K)*P)+((((1600:ℤ):K)*R)+(((-5:ℤ):K)*J))))) := by
    convert ((r1.add hH).sub (hG.num 2)) using 1
    push_cast
    ring
  have r2 := ((dU.num (2)).add ((dY.num (384)).add ((dP.num (-168)).add ((dR.num (1600)).add (dJ.num (-5)))))).next tan nd scale o2
  have o3 : Tiny134 O s ((((-1:ℤ):K)*V)+((((1:ℤ):K)*U)+((((1116:ℤ):K)*Y)+((((-340:ℤ):K)*P)+((((4792:ℤ):K)*R)+(((-16:ℤ):K)*J)))))) := by
    convert ((r2.add hH).sub hG) using 1
    push_cast
    ring
  have r3 := ((dV.num (-1)).add ((dU.num (1)).add ((dY.num (1116)).add ((dP.num (-340)).add ((dR.num (4792)).add (dJ.num (-16))))))).next tan nd scale o3
  have o4 : Tiny134 O s ((((-2:ℤ):K)*V)+((((3192:ℤ):K)*Y)+((((-704:ℤ):K)*P)+((((14032:ℤ):K)*R)+(((-48:ℤ):K)*J))))) := by
    convert (r3.add hH) using 1
    push_cast
    ring
  have p : Tiny134 O s P := by
    apply Tiny134.unit138 co 96 (by decide)
    convert ((o1.num (-3)).add ((o2.num (7)).add ((o3.num (-5)).add (o4.num (1))))) using 1
    push_cast
    ring
  obtain ⟨r,j⟩ := kill p
  refine ⟨?_,?_,?_,?_,?_,?_,p⟩
  · apply Tiny134.unit138 co 224 (by decide)
    convert ((o0.num (112)).add ((o1.num (-302)).add ((o2.num (531)).add ((o3.num (-268)).add ((o4.num (39)).add ((r.num (14560)).add (j.num (-63)))))))) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co 48 (by decide)
    convert ((o1.num (186)).add ((o2.num (-377)).add ((o3.num (196)).add ((o4.num (-29)).add ((r.num (-7968)).add (j.num (45))))))) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co 56 (by decide)
    convert ((o1.num (-99)).add ((o2.num (251)).add ((o3.num (-149)).add ((o4.num (25)).add ((r.num (3584)).add (j.num (-28))))))) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co 56 (by decide)
    convert ((o1.num (71)).add ((o2.num (-125)).add ((o3.num (65)).add ((o4.num (-11)).add ((hH.num (28)).add ((hG.num (28)).add ((r.num (14784)).add (j.num (-70))))))))) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co 4 (by decide)
    convert ((o1.num (-6)).add ((o2.num (11)).add ((o3.num (-6)).add ((o4.num (1)).add ((hH.num (-2)).add ((hG.num (2)).add ((r.num (-576)).add (j.num (-1))))))))) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co 448 (by decide)
    convert ((o1.num (-2)).add ((o2.num (5)).add ((o3.num (-4)).add ((o4.num (1)).add ((r.num (-2016)).add (j.num (7))))))) using 1
    push_cast
    ring

end QSR.Integration.Ord.AxisField.Lower
