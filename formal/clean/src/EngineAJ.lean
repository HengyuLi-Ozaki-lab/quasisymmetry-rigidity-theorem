import ExcludeAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAJ
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem engine (co : ConstantsIn O) (g : Tangent69 h O η)
    {A R D H F G i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 : ResidueField O}
    (dA : Pair74 h O η ρ A (D + H - i0/2 + i1/2 + i2/8 + 3*i6/16 - 3*i7/16 - i8/2 + i9/4))
    (dR : Pair74 h O η ρ R (-4*A + 4*H - i0/2 + i1/2 + i10 + i3/4 - 5*i6/8 + i7/2 - 13*i8/2 + i9))
    (dD : Pair74 h O η ρ D (F - 2*H + i0/2 - i1/2 - i2/4 - i5/8 - i6/8 + 7*i7/8 + i8 - i9/2))
    (dH : Pair74 h O η ρ H (G + 2*H - i0/2 + i1/2 + i6/4 + 3*i8 - i9/2))
    (di0 : Pair74 h O η ρ i0 (-2*i0))
    (di1 : Pair74 h O η ρ i1 (0))
    (di2 : Pair74 h O η ρ i2 (0))
    (di3 : Pair74 h O η ρ i3 (2*i3))
    (di4 : Pair74 h O η ρ i4 (0))
    (di5 : Pair74 h O η ρ i5 (4*i5))
    (di6 : Pair74 h O η ρ i6 (2*i6))
    (di7 : Pair74 h O η ρ i7 (0))
    (di8 : Pair74 h O η ρ i8 (i7/2 - 2*i8))
    (di9 : Pair74 h O η ρ i9 (i6/2))
    (di10 : Pair74 h O η ρ i10 (-2*i10 + i2/2))
    (r0 : -2*A + D + H - i0/2 + i1/2 + 3*i2/8 + 3*i6/16 - 5*i7/16 - 13*i8/2 + i9/4=0)
    (r1 : 2*D + F - G - 2*H - 8*i0 - i1 - i5/8 + 5*i7/4 - 13*i8 + i9/2=0)
    (r2 : 90*A - 13*D + 2*F + 26*G - 61*H + 24*R + 917*i0/2 - 13*i1/2 + 12*i10 + 25*i2/8 - 3*i3 - 3*i4 - i5/4 + 197*i6/16 - 2491*i7/16 + 1557*i8/2 - 189*i9/4=0)
    : 6*i0-i1-i7-3*i8=0 ∧ 4*i1+7*i7=0 ∧ (i0=0 → i1=0 → i2=0 → i3=0 → i4=0 → i5=0 → i6=0 → i7=0 → i8=0 → i9=0 → i10=0 → A=0 ∧ R=0 ∧ D=0 ∧ H=0 ∧ F=0 ∧ G=0) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have k0 : -32*A + 16*D + 16*H - 8*i0 + 8*i1 + 6*i2 + 3*i6 - 5*i7 - 104*i8 + 4*i9=0 := by linear_combination 16*r0
  have t0 := ((((((((((negPair74 (dA.num 32)).add (dD.num 16)).add (dH.num 16)).add (negPair74 (di0.num 8))).add (di1.num 8)).add (di2.num 6)).add (di6.num 3)).add (negPair74 (di7.num 5))).add (negPair74 (di8.num 104))).add (di9.num 4))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t0
  have r3 : -16*D + 8*F + 8*G - 16*H + 16*i0 - 8*i1 - 4*i2 - i5 + 2*i6 - 16*i7 + 144*i8 - 12*i9=0 := by
    have u := t0.zero g (by linear_combination k0)
    linear_combination (1/2) * u
  have k1 : 480*A + 208*D - 304*H + 128*R + 1784*i0 - 24*i1 + 64*i10 + 54*i2 - 16*i3 - 16*i4 + 47*i6 - 601*i7 + 1976*i8 - 108*i9=0 := by
    linear_combination (16/3)*r2 + (64)*r1 + (-28/3)*r3
  have t1 := ((((((((((((((dA.num 480).add (dR.num 128)).add (dD.num 208)).add (negPair74 (dH.num 304))).add (di0.num 1784)).add (negPair74 (di1.num 24))).add (di2.num 54)).add (negPair74 (di3.num 16))).add (negPair74 (di4.num 16))).add (di6.num 47)).add (negPair74 (di7.num 601))).add (di8.num 1976)).add (negPair74 (di9.num 108))).add (di10.num 64))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t1
  have r4 : -256*A + 240*D + 104*F - 152*G - 16*H - 1808*i0 + 24*i1 + 20*i2 - 13*i5 - 26*i6 + 572*i7 - 2864*i8 + 148*i9=0 := by
    have u := t1.zero g (by linear_combination k1)
    linear_combination (1/2) * u
  have k2 : -64*A - 16*D + 48*H - 184*i0 + 32*i1 + 2*i2 - 5*i6 + 91*i7 - 192*i8 + 12*i9=0 := by
    linear_combination (1/4)*r4 + (-32)*r1 + (3/4)*r3
  have t2 := ((((((((((negPair74 (dA.num 64)).add (negPair74 (dD.num 16))).add (dH.num 48)).add (negPair74 (di0.num 184))).add (di1.num 32)).add (di2.num 2)).add (negPair74 (di6.num 5))).add (di7.num 91)).add (negPair74 (di8.num 192))).add (di9.num 12))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t2
  have r5 : -32*D - 8*F + 24*G + 32*H + 184*i0 - 2*i2 + i5 - i6 - 49*i7 + 272*i8 - 16*i9=0 := by
    have u := t2.zero g (by linear_combination k2)
    linear_combination (1/2) * u
  have k3 : 16*D + 16*H + 40*i0 - 8*i1 + 2*i2 - 3*i6 - 13*i7 - 80*i8 + 4*i9=0 := by
    linear_combination (1)*r5 + (16)*r1 + (-1)*r3
  have t3 := (((((((((dD.num 16).add (dH.num 16)).add (di0.num 40)).add (negPair74 (di1.num 8))).add (di2.num 2)).add (negPair74 (di6.num 3))).add (negPair74 (di7.num 13))).add (negPair74 (di8.num 80))).add (di9.num 4))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t3
  have r6 : 8*F + 8*G - 40*i0 - 2*i2 - i5 - i6 - 13*i7 + 112*i8 - 8*i9=0 := by
    have u := t3.zero g (by linear_combination k3)
    linear_combination (1/2) * u
  have k4 : 16*D + 16*H - 56*i0 + 8*i1 + 2*i2 - 3*i6 + 3*i7 - 32*i8 + 4*i9=0 := by
    linear_combination (1)*r6 + (-1)*r3
  have t4 := (((((((((dD.num 16).add (dH.num 16)).add (negPair74 (di0.num 56))).add (di1.num 8)).add (di2.num 2)).add (negPair74 (di6.num 3))).add (di7.num 3)).add (negPair74 (di8.num 32))).add (di9.num 4))
  simp only [Nat.cast_ofNat,Nat.cast_one] at t4
  have r7 : 8*F + 8*G + 56*i0 - 2*i2 - i5 - i6 - i7 + 64*i8 - 8*i9=0 := by
    have u := t4.zero g (by linear_combination k4)
    linear_combination (1/2) * u
  refine ⟨?_,?_,?_⟩
  · linear_combination (1)*r1 + (1/16)*r5 + (-1/16)*r6
  · linear_combination (-4)*r1 + (-1/4)*r5 + (1/4)*r7
  intro z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination (-1/2)*r0 + (1/2)*r1 + (-1/32)*r3 + (1/32)*r5 + (-3/2)*z0 + (1/2)*z1 + (1/8)*z2 + (3/16)*z6 + (1/4)*z7 + (-3/4)*z8
  · linear_combination (-1/8)*r0 + (-2)*r1 + (1/24)*r2 + (1/192)*r3 + (1/64)*r4 + (-1/32)*r5 + (-5/4)*z0 + (-2)*z1 + (-7/16)*z2 + (1/8)*z3 + (1/8)*z4 + (-1/8)*z6 + (-23/16)*z7 + (-27/4)*z8 + (1/4)*z9 + (-1/2)*z10
  · linear_combination (1/2)*r0 + (3/4)*r1 + (-7/256)*r3 + (-1/256)*r4 + (1/64)*r5 + (-13/4)*z0 + (3/8)*z1 + (-3/16)*z2 + (-1/8)*z6 + (57/32)*z7 + (3/2)*z8
  · linear_combination (-1/2)*r0 + (1/4)*r1 + (-9/256)*r3 + (1/256)*r4 + (3/64)*r5 + (3/4)*z0 + (1/8)*z1 + (1/16)*z2 + (5/16)*z6 + (-31/32)*z7 + (7/2)*z8 + (-1/4)*z9
  · linear_combination (-1)*r0 + (1)*r1 + (-1/128)*r3 + (1/128)*r4 + (3/32)*r5 + (9/2)*z0 + (5/4)*z1 + (3/8)*z2 + (1/8)*z5 + (1/2)*z6 + (-25/16)*z7 + (9/2)*z8
  · linear_combination (1)*r0 + (1)*r1 + (1/128)*r3 + (-1/128)*r4 + (1/32)*r5 + (-23/2)*z0 + (3/4)*z1 + (-1/8)*z2 + (-3/8)*z6 + (83/16)*z7 + (-25/2)*z8 + (1)*z9

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
