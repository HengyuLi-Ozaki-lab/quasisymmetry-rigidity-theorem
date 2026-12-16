import Check136
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η ρ s : K}
    {σ : ℕ → K} {aa d : ResidueField O}

theorem cubic136 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mi : ∀ j, σ j ∈ intrinsic h) (c : Side136 O σ)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (hp : Tiny134 O (σ 1^3*σ 13^2) (rowP131.eval σ))
    (hm : Tiny134 O (σ 1^3*σ 13^2) (rowM131.eval σ))
    (hn : Tiny134 O (σ 1^3*σ 13^2) (rowN131.eval σ)) :
    Tiny134 O (σ 1*σ 13^2) (packB136.eval σ) ∧ Tiny134 O (σ 1^3*σ 13^2) (rowS131.eval σ) := by
  have mem := c.mem
  have sg := c.sg
  letI : CharZero (ResidueField O) := co.characteristic
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have r3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have r36 : Reduces O 36 36 := by simpa only [map_ofNat] using co.specialize (36:ℂ)
  have dp : Tiny134 O (σ 1^3*σ 13^2) ((diff131 drive131 rowP131).eval σ) := by
    rw [← diff_spec131 law rowP131 goodP131]
    exact rate105 h tan nd scale (intrinsic131 h mi rowP131) hp
  have plus : Tiny134 O (σ 1^3*σ 13^2) (plusF131.eval σ) :=
    hm.add (dp.mul (intCast_mem O.toSubring (3:ℤ)))
  have minus : Tiny134 O (σ 1^3*σ 13^2) (minusL131.eval σ) :=
    (dp.mul (intCast_mem O.toSubring (3:ℤ))).add (hm.mul (intCast_mem O.toSubring (-1:ℤ)))
  have ss : Tiny134 O (σ 1^3*σ 13^2) (rowS131.eval σ) := by
    have eq := c.sound testfirst136
    have rest := (hn.mul (intCast_mem O.toSubring (-3:ℤ))).add
      ((plus.mul (member131 mem rowNF131)).add
        ((minus.mul (member131 mem rowNL131)).add
          (hp.mul (O.mul_mem _ _ (intCast_mem O.toSubring (3:ℤ)) (member131 mem rowNU131)))))
    let R := Form65.add (.mul (.lit (-3)) rowN131)
      (.add (.mul rowNF131 plusF131)
        (.add (.mul rowNL131 minusL131) (.mul (.mul (.lit 3) rowNU131) rowP131)))
    change Tiny134 O (σ 1^3*σ 13^2) (R.eval σ) at rest
    change Tiny134 O (σ 1^3*σ 13^2) ((((36:ℤ):K)*σ 2)*rowS131.eval σ + R.eval σ) at eq
    have aux := eq.sub rest
    rw [add_sub_cancel_right,Int.cast_ofNat] at aux
    exact aux.cancel (r36.mul ra) (mul_ne_zero (by norm_num) na)
  have eq := c.sound testsecond136
  let R := rem136
  have rest : Tiny134 O (σ 1^3*σ 13^2) (R.eval σ) :=
    (plus.mul (member131 mem (.mul (.lit (-1)) rowRF131))).add
      ((hp.mul (member131 mem (.mul (.lit (-1)) rowRU131))).add
       (ss.mul (member131 mem (.mul (.lit (-3)) rowRS131))))
  change Tiny134 O (σ 1^3*σ 13^2) ((((4:ℤ):K)*((((12:ℤ):K) * (diff131 drive131 rowS131).eval σ) +
    R.eval σ)) + ((-1:ℤ):K)*(σ 1*σ 1*packB136.eval σ)) at eq
  rw [← diff_spec131 law rowS131 goodS131,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg,
    ← pow_two] at eq
  have ds := ss.rate tan nd scale (intrinsic131 h mi rowS131)
  have top := ((ds.mul (intCast_mem O.toSubring (12:ℤ))).add rest).mul
    (intCast_mem O.toSubring (4:ℤ))
  have aux := top.sub eq
  rw [sub_sub_cancel] at aux
  exact ⟨aux.peel c.ng,ss⟩

end QSR.Integration.Ord.AxisField.Lower
