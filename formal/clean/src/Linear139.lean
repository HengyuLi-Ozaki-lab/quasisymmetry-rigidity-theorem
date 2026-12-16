import Forms139
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
    {h : Ready u m} {O : ValuationSubring K} {s ρ η : K} {d : ResidueField O}
    {U F L M N X V B R J : K}

theorem linear139 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (o0 : Tiny134 O s ((((1:ℤ):K)*U)+((((-1:ℤ):K)*X)+(((5:ℤ):K)*R))))
    (hH : Tiny134 O s ((((-1:ℤ):K)*U)+((((1:ℤ):K)*F)+((((-1:ℤ):K)*L)+((((1:ℤ):K)*X)+((((2:ℤ):K)*V)+((((5:ℤ):K)*B)+(((3:ℤ):K)*R))))))))
    (hG : Tiny134 O s ((((2:ℤ):K)*U)+((((1:ℤ):K)*L)+((((-3:ℤ):K)*M)+((((-2:ℤ):K)*N)+((((-2:ℤ):K)*X)+((((1:ℤ):K)*V)+((((-1:ℤ):K)*B)+((((5:ℤ):K)*R)+(((1:ℤ):K)*J))))))))))
    (dU : Step138 h O s ρ U ((((2:ℤ):K)*U)+((((1:ℤ):K)*F)+((((1:ℤ):K)*L)+((((-1:ℤ):K)*X)+((((-1:ℤ):K)*V)+((((-1:ℤ):K)*B)+(((4:ℤ):K)*R))))))))
    (dM : Step138 h O s ρ M ((((-3:ℤ):K)*M)+(((-1:ℤ):K)*N)))
    (dN : Step138 h O s ρ N ((((1:ℤ):K)*M)+(((-1:ℤ):K)*N)))
    (dX : Step138 h O s ρ X ((((-1:ℤ):K)*X)+(((-1:ℤ):K)*V)))
    (dV : Step138 h O s ρ V ((((1:ℤ):K)*X)+(((1:ℤ):K)*V)))
    (dB : Step138 h O s ρ B ((((-1:ℤ):K)*X)+(((-1:ℤ):K)*V)))
    (dR : Step138 h O s ρ R ((0:ℤ):K))
    (dJ : Step138 h O s ρ J ((0:ℤ):K))
    : Tiny134 O s M ∧ Tiny134 O s N ∧ Tiny134 O s (X+V) ∧
      Tiny134 O s (3*X-2*B-2*R-J) ∧
      (Tiny134 O s B → Tiny134 O s R → Tiny134 O s J →
       Tiny134 O s U ∧ Tiny134 O s F ∧ Tiny134 O s L) := by
  have r0 := ((dU.num (1)).add ((dX.num (-1)).add (dR.num (5)))).next tan nd scale o0
  have o1 : Tiny134 O s ((((-1:ℤ):K)*U)+((((6:ℤ):K)*M)+((((4:ℤ):K)*N)+((((3:ℤ):K)*X)+((((-4:ℤ):K)*V)+((((-4:ℤ):K)*B)+((((-9:ℤ):K)*R)+(((-2:ℤ):K)*J)))))))) := by
    convert ((r0.sub hH).sub (hG.num 2)) using 1
    push_cast
    ring
  have r1 := ((dU.num (-1)).add ((dM.num (6)).add ((dN.num (4)).add ((dX.num (3)).add ((dV.num (-4)).add ((dB.num (-4)).add ((dR.num (-9)).add (dJ.num (-2))))))))).next tan nd scale o1
  have o2 : Tiny134 O s ((((1:ℤ):K)*U)+((((-20:ℤ):K)*M)+((((-14:ℤ):K)*N)+((((-5:ℤ):K)*X)+((((2:ℤ):K)*V)+((((4:ℤ):K)*B)+((((9:ℤ):K)*R)+(((2:ℤ):K)*J)))))))) := by
    convert ((r1.add hH).add (hG.num 2)) using 1
    push_cast
    ring
  have r2 := ((dU.num (1)).add ((dM.num (-20)).add ((dN.num (-14)).add ((dX.num (-5)).add ((dV.num (2)).add ((dB.num (4)).add ((dR.num (9)).add (dJ.num (2))))))))).next tan nd scale o2
  have o3 : Tiny134 O s ((((-1:ℤ):K)*U)+((((52:ℤ):K)*M)+((((38:ℤ):K)*N)+((((5:ℤ):K)*X)+((((-2:ℤ):K)*V)+((((-4:ℤ):K)*B)+((((-9:ℤ):K)*R)+(((-2:ℤ):K)*J)))))))) := by
    convert ((r2.sub hH).sub (hG.num 2)) using 1
    push_cast
    ring
  have r3 := ((dU.num (-1)).add ((dM.num (52)).add ((dN.num (38)).add ((dX.num (5)).add ((dV.num (-2)).add ((dB.num (-4)).add ((dR.num (-9)).add (dJ.num (-2))))))))).next tan nd scale o3
  have o4 : Tiny134 O s ((((1:ℤ):K)*U)+((((-124:ℤ):K)*M)+((((-94:ℤ):K)*N)+((((-5:ℤ):K)*X)+((((2:ℤ):K)*V)+((((4:ℤ):K)*B)+((((9:ℤ):K)*R)+(((2:ℤ):K)*J)))))))) := by
    convert ((r3.add hH).add (hG.num 2)) using 1
    push_cast
    ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Tiny134.unit138 co 8 (by decide)
    convert ((o2.num (7)).add ((o3.num (10)).add (o4.num (3)))) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co 8 (by decide)
    convert ((o2.num (-9)).add ((o3.num (-13)).add (o4.num (-4)))) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co 8 (by decide)
    convert ((o1.num (-4)).add ((o2.num (-8)).add ((o3.num (-5)).add (o4.num (-1))))) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co 8 (by decide)
    convert ((o0.num (4)).add ((o1.num (-4)).add ((o2.num (-19)).add ((o3.num (-14)).add (o4.num (-3)))))) using 1
    push_cast
    ring
  intro b r j
  refine ⟨?_,?_,?_⟩
  · apply Tiny134.unit138 co 24 (by decide)
    convert ((o0.num (28)).add ((o1.num (-4)).add ((o2.num (-19)).add ((o3.num (-14)).add ((o4.num (-3)).add ((b.num (16)).add ((r.num (-104)).add (j.num (8))))))))) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co 8 (by decide)
    convert ((o0.num (-4)).add ((o1.num (8)).add ((o2.num (8)).add ((o3.num (5)).add ((o4.num (1)).add ((hH.num (8)).add ((hG.num (8)).add ((b.num (-16)).add (r.num (-8)))))))))) using 1
    push_cast
    ring
  · apply Tiny134.unit138 co 24 (by decide)
    convert ((o0.num (-44)).add ((o1.num (8)).add ((o2.num (14)).add ((o3.num (13)).add ((o4.num (3)).add ((hG.num (24)).add ((b.num (40)).add ((r.num (136)).add (j.num (-16)))))))))) using 1
    push_cast
    ring

end QSR.Integration.Ord.AxisField.Lower
