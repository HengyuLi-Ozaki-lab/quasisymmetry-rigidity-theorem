import Top135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η ρ t y z s : K}
    {σ : ℕ → K} {aa d : ResidueField O}

theorem cubic135 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (mi : ∀ j, σ j ∈ intrinsic h) (c : Side135 O σ t y z s)
    (ra : Reduces O (σ 2) aa) (na : aa ≠ 0)
    (law : ∀ i : ℕ, i < 16 → ρ*δ (σ i) = (drive131 i).eval σ)
    (hp : Tiny134 O (t^3*s/y) (rowP131.eval σ))
    (hm : Tiny134 O (t^3*s/y) (rowM131.eval σ))
    (hn : Tiny134 O (t^3*s/y) (rowN131.eval σ)) :
    Tiny134 O (t*s/y^3) (H135.eval σ) ∧ Tiny134 O (t^3*s/y) (rowS131.eval σ) := by
  have short {p q : Form65} (mem : q.eval σ ∈ O)
      (ok : check135 0 0 false (.add p (.mul (.lit (-1)) q)) = true) : p.eval σ ∈ O := by
    have small := c.sound ok
    change Reduces O ((p.eval σ + ((-1:ℤ):K)*q.eval σ)/(t^0/y^0)) 0 at small
    rw [pow_zero,pow_zero,div_one,div_one] at small
    have eq := O.sub_mem (as_member small)
      (O.mul_mem _ _ (intCast_mem O.toSubring (-1:ℤ)) mem)
    rwa [add_sub_cancel_right] at eq
  have two := c.mem 2 (.inl (by decide))
  have nf := short (p:=rowNF131) (q:=(.lit 0)) (intCast_mem O.toSubring (0:ℤ)) testNF135
  have nl := short (p:=rowNL131) (q:=(.mul (.lit 6) (.atom 2))) (O.mul_mem _ _ (intCast_mem O.toSubring (6:ℤ)) two) testNL135
  have nu := short (p:=rowNU131) (q:=(.mul (.lit (-24)) (.atom 2))) (O.mul_mem _ _ (intCast_mem O.toSubring (-24:ℤ)) two) testNU135
  have rf := short (p:=rowRF131) (q:=(.lit 4)) (intCast_mem O.toSubring (4:ℤ)) testRF135
  have ru := short (p:=rowRU131) (q:=(.lit 24)) (intCast_mem O.toSubring (24:ℤ)) testRU135
  have rs := short (p:=rowRS131) (q:=(.lit (-4))) (intCast_mem O.toSubring (-4:ℤ)) testRS135
  letI : CharZero (ResidueField O) := co.characteristic
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have r3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have r36 : Reduces O 36 36 := by simpa only [map_ofNat] using co.specialize (36:ℂ)
  have dp : Tiny134 O (t^3*s/y) ((diff131 drive131 rowP131).eval σ) := by
    rw [← diff_spec131 law rowP131 goodP131]
    exact rate105 h tan nd scale (intrinsic131 h mi rowP131) hp
  have plus : Tiny134 O (t^3*s/y) (plusF131.eval σ) :=
    hm.add (dp.mul (intCast_mem O.toSubring (3:ℤ)))
  have minus : Tiny134 O (t^3*s/y) (minusL131.eval σ) :=
    (dp.mul (intCast_mem O.toSubring (3:ℤ))).add (hm.mul (intCast_mem O.toSubring (-1:ℤ)))
  have ss : Tiny134 O (t^3*s/y) (rowS131.eval σ) := by
    have eq := c.sound testfirst135
    simp only [if_true,pow_one] at eq
    have rest := (hn.mul (intCast_mem O.toSubring (-3:ℤ))).add
      ((plus.mul (nf)).add
        ((minus.mul (nl)).add
          (hp.mul (O.mul_mem _ _ (intCast_mem O.toSubring (3:ℤ)) (nu)))))
    let R := Form65.add (.mul (.lit (-3)) rowN131)
      (.add (.mul rowNF131 plusF131)
        (.add (.mul rowNL131 minusL131) (.mul (.mul (.lit 3) rowNU131) rowP131)))
    change Tiny134 O (t^3*s/y) (R.eval σ) at rest
    change Tiny134 O (t^3*s/y) ((((36:ℤ):K)*σ 2)*rowS131.eval σ + R.eval σ) at eq
    have aux := eq.sub rest
    rw [add_sub_cancel_right,Int.cast_ofNat] at aux
    exact aux.cancel (r36.mul ra) (mul_ne_zero (by norm_num) na)
  have piv : Reduces O (pivot131.eval σ) 2 := by
    have aux := c.sound testV135
    change Reduces O ((pivot131.eval σ + ((-1:ℤ):K)*((2:ℤ):K))/(t^0/y^0)) 0 at aux
    rw [pow_zero,pow_zero,div_one,div_one,Int.cast_neg,Int.cast_one,Int.cast_ofNat,
      neg_one_mul,← sub_eq_add_neg] at aux
    simpa only [sub_add_cancel,zero_add] using aux.add r2
  have eq := c.sound testsecond135
  simp only [if_true,pow_one] at eq
  let R := Form65.add (.mul (.mul (.lit (-1)) rowRF131) plusF131)
        (.add (.mul (.mul (.lit (-1)) rowRU131) rowP131)
          (.mul (.mul (.lit (-3)) rowRS131) rowS131))
  have rest : Tiny134 O (t^3*s/y) (R.eval σ) :=
    (plus.mul (O.mul_mem _ _ (intCast_mem O.toSubring (-1:ℤ)) rf)).add
      ((hp.mul (O.mul_mem _ _ (intCast_mem O.toSubring (-1:ℤ)) ru)).add
       (ss.mul (O.mul_mem _ _ (intCast_mem O.toSubring (-3:ℤ)) rs)))
  change Tiny134 O (t^3*s/y) ((((12:ℤ):K) * (diff131 drive131 rowS131).eval σ) +
    ((((-3:ℤ):K)*pivot131.eval σ)*targetH131.eval σ + R.eval σ)) at eq
  rw [← diff_spec131 law rowS131 goodS131,Int.cast_neg,Int.cast_ofNat,Int.cast_ofNat,
    neg_mul,neg_mul,← add_assoc,← sub_eq_add_neg] at eq
  have out := eq.sub rest
  rw [add_sub_cancel_right] at out
  have ds := ss.rate tan nd scale (intrinsic131 h mi rowS131)
  have mk := (ds.mul (show (12:K) ∈ O from natCast_mem O.toSubring 12)).sub out
  rw [sub_sub_cancel] at mk
  have th := mk.cancel (r3.mul piv) (by norm_num)
  have tail := c.sound testH135
  simp only [if_true,pow_one] at tail
  change Tiny134 O (t^3*s/y) (targetH131.eval σ +
    ((-1:ℤ):K)*(σ 1*σ 1*H135.eval σ)) at tail
  rw [Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg,← pow_two] at tail
  have aux := th.sub tail
  rw [sub_sub_cancel] at aux
  refine ⟨?_,ss⟩
  unfold Tiny134 at aux ⊢
  rw [c.gt] at aux
  convert aux using 1
  have nt := c.nt
  have ny := c.ny
  rw [div_div_eq_mul_div,div_div_eq_mul_div]
  symm
  calc
    _ = t^2*(H135.eval σ*y^3)/(t^2*(t*s)) := by ring
    _ = _ := mul_div_mul_left _ _ (pow_ne_zero 2 nt)

end QSR.Integration.Ord.AxisField.Lower

