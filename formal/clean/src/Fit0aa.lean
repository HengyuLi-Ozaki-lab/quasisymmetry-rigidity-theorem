import Read0aa
import Torque0aa
import Jets0aa

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Strong0aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y

def fitted (h : Ready u m) (r : Remaining) :=
  let e := (X h)⁻¹
  grid h r (W h) (torque h) (bend h) (corr h) (dx2 h e) (dx3 h e) (dx4 h e)
    (δ (torque h)/e) (δ (δ (torque h))) (e*δ (δ (δ (torque h))))

theorem read_same (h : Ready u m) (r : Remaining) (nx : X h ≠ 0) (p : Term55) :
    pval (symbolW0q h r) (remap plain p) =
    pval (fitted h r) (remap refined p) := by
  rw [remap_pval,remap_pval]
  congr 1
  funext i
  by_cases hi : 55 < i
  · have z : ¬((2 ≤ i ∧ i ≤ 15) ∨ (41 ≤ i ∧ i ≤ 46) ∨ (52 ≤ i ∧ i ≤ 55)) := by omega
    have t : ¬((2 ≤ i ∧ i ≤ 15) ∨ i=41 ∨ i=52) := by omega
    simp only [plain,refined,if_neg z,if_neg t,if_neg (show i≠0 by omega),if_neg (show i≠42 by omega),
      if_neg (show i≠43 by omega),if_neg (show i≠44 by omega),if_neg (show i≠45 by omega),
      if_neg (show i≠46 by omega),if_neg (show i≠53 by omega),if_neg (show i≠54 by omega),
      if_neg (show i≠55 by omega)]
    rfl
  have ub : i ≤ 55 := le_of_not_gt hi
  interval_cases i <;> first | rfl | skip
  · change k h^2 = bend h-((4:ℕ):K)*X h^2
    simp only [bend,Nat.cast_ofNat,add_sub_cancel_right]
  · change δ (X h) = corr h+X h^2
    exact (sub_add_cancel _ _).symm
  · change δ (δ (X h)) = dx2 h (X h)⁻¹*X h+((2:ℕ):K)*X h^3
    unfold dx2
    simp only [Nat.cast_ofNat]
    field_simp
  · change δ (δ (δ (X h))) = dx3 h (X h)⁻¹*X h^2+((6:ℕ):K)*X h^4
    unfold dx3
    simp only [Nat.cast_ofNat]
    field_simp
  · change δ (δ (δ (δ (X h)))) = dx4 h (X h)⁻¹*X h^3+((24:ℕ):K)*X h^5
    unfold dx4
    simp only [Nat.cast_ofNat]
    field_simp
  · change δ (torque h) = δ (torque h)/(X h)⁻¹/X h
    field_simp
  · change δ (δ (δ (torque h))) = (X h)⁻¹*δ (δ (δ (torque h)))*X h
    field_simp

theorem fit_scaled (h : Ready u m) (r : Remaining)
    (g : MovingW0j h O (X h)⁻¹ 1) (sc : Scaled O (X h)⁻¹ (symbolW0q h r))
    (it : torque h∈O)
    {c s : ResidueField O} (rc : Reduces O (corr h) c) (rb : Reduces O (bend h) (-4*c))
    (rs : Reduces O (δ (torque h)/(X h)⁻¹) s) : Scaled O (X h)⁻¹ (fitted h r) := by
  have nb : (X h)⁻¹*basis (fitted h r) = realInclusion m.a := by
    change (X h)⁻¹*(X h*realInclusion m.a) = realInclusion m.a
    rw [← mul_assoc,g.one,one_mul]
  refine ⟨g.co,as_member g.te,?_,?_,?_⟩
  · rw [nb]
    simpa only [map_inv₀] using g.co ((m.a:ℂ)⁻¹)
  · rw [nb]
    exact (map_ne_zero realInclusion).mpr m.a_ne
  obtain ⟨a2,a3,a4⟩ := jets g rc
  obtain ⟨t2,t3⟩ := torque_jets g rs
  intro i hi
  by_cases iz : i=0
  · subst i
    change (X h)⁻¹^1 * X h∈O
    rw [pow_one,g.one]
    exact O.one_mem
  apply O.toSubring.mul_mem (O.pow_mem (as_member g.te) _)
  change fitted h r i∈O
  simp only [fitted,grid,if_neg iz]
  split
  · exact as_member rb
  split
  · next pr =>
      have f := sc.bounds i hi
      have pi : price i=0 := by unfold price;split_ifs <;> omega
      rwa [pi,pow_zero,one_mul] at f
  split_ifs
  · exact as_member rc
  · exact as_member a2
  · exact as_member a3
  · exact as_member a4
  · exact as_member rs
  · exact as_member t2
  · exact as_member t3
  · exact g.iw
  · exact it
  · exact O.zero_mem

theorem vanish_refined (r : Remaining) (rows : FieldRows h r)
    (g : MovingW0j h O (X h)⁻¹ 1) (ok : X h/k h∈O)
    (z : Scaled O (X h)⁻¹ (fitted h r)) : Reduces O (pval (fitted h r) head4) 0 := by
  have nx : X h ≠ 0 := by intro q;have v := g.one;rw [q,mul_zero] at v;exact zero_ne_one v
  have a := vanish r rows g ok
  rw [read_same _ _ nx] at a
  have b := pval_spec _ (right_ne_zero_of_mul z.nz)
  have d := transfer z g.te ((b (.mul (.pow (.atom 0) 4) head4)).plus (b (remap refined layers)).neg)
    testRefined
  have y := a.add d
  rw [zero_add] at y
  change Reduces O ((X h)⁻¹^4*_+(X h)⁻¹^4*(X h^4*pval (fitted h r) head4+ -_)) 0 at y
  rw [←mul_add,add_comm _ (-_),←add_assoc,add_neg_cancel,zero_add,inv_pow,inv_mul_cancel_left₀
    (pow_ne_zero _ nx)] at y
  exact y
end QSR.Integration.Ord.AxisField.Lower.Strong0aa
