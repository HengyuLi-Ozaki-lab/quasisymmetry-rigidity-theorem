import DataHom2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 85000

variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
variable {p m : F} {P M : ResidueField O}

private theorem moveH2g (hp : Reduces O p P) (hm : Reduces O m M) :
    Reduces O (homH2g p m) (homH2g P M) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := (((((((num 1).mul (hp.pow 8)).add ((num 4).mul ((hp.pow 7).mul (hm.pow 1)))).add ((((num 26).mul (hp.pow 7)).neg).add ((((num 14).mul ((hp.pow 6).mul (hm.pow 2))).neg).add ((num 236).mul ((hp.pow 6).mul (hm.pow 1)))))).add (((((num 500).mul (hp.pow 6)).neg).add (((num 36).mul ((hp.pow 5).mul (hm.pow 3))).neg)).add ((((num 45).mul ((hp.pow 5).mul (hm.pow 2))).neg).add (((num 2120).mul ((hp.pow 5).mul (hm.pow 1))).add (((num 3368).mul (hp.pow 5)).neg))))).add (((((num 75).mul ((hp.pow 4).mul (hm.pow 4))).add (((num 718).mul ((hp.pow 4).mul (hm.pow 3))).neg)).add (((num 1064).mul ((hp.pow 4).mul (hm.pow 2))).add (((num 8256).mul ((hp.pow 4).mul (hm.pow 1))).add (((num 12080).mul (hp.pow 4)).neg)))).add ((((num 20).mul ((hp.pow 3).mul (hm.pow 5))).add ((((num 131).mul ((hp.pow 3).mul (hm.pow 4))).neg).add (((num 2506).mul ((hp.pow 3).mul (hm.pow 3))).neg))).add (((num 6382).mul ((hp.pow 3).mul (hm.pow 2))).add (((num 18016).mul ((hp.pow 3).mul (hm.pow 1))).add (((num 25568).mul (hp.pow 3)).neg)))))).add (((((((num 50).mul ((hp.pow 2).mul (hm.pow 6))).neg).add ((num 440).mul ((hp.pow 2).mul (hm.pow 5)))).add ((((num 528).mul ((hp.pow 2).mul (hm.pow 4))).neg).add ((((num 3580).mul ((hp.pow 2).mul (hm.pow 3))).neg).add ((num 10356).mul ((hp.pow 2).mul (hm.pow 2)))))).add ((((num 26176).mul ((hp.pow 2).mul (hm.pow 1))).add (((num 32192).mul (hp.pow 2)).neg)).add (((num 270).mul ((hp.pow 1).mul (hm.pow 6))).add ((((num 300).mul ((hp.pow 1).mul (hm.pow 5))).neg).add (((num 2554).mul ((hp.pow 1).mul (hm.pow 4))).neg))))).add ((((((num 10068).mul ((hp.pow 1).mul (hm.pow 3))).neg).add ((num 2104).mul ((hp.pow 1).mul (hm.pow 2)))).add (((num 26624).mul ((hp.pow 1).mul (hm.pow 1))).add ((((num 22400).mul (hp.pow 1)).neg).add (((num 340).mul (hm.pow 6)).neg)))).add ((((num 1040).mul (hm.pow 5)).add (((num 3468).mul (hm.pow 4)).add (((num 5520).mul (hm.pow 3)).neg))).add ((((num 1568).mul (hm.pow 2)).neg).add (((num 13824).mul (hm.pow 1)).add ((num 6656).neg)))))))
  unfold homH2g
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem moveK2g (hp : Reduces O p P) (hm : Reduces O m M) :
    Reduces O (homK2g p m) (homK2g P M) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((((num 4).mul (hp.pow 7)).neg).add ((num 2).mul ((hp.pow 6).mul (hm.pow 1)))).add ((((num 32).mul (hp.pow 6)).neg).add ((num 50).mul ((hp.pow 5).mul (hm.pow 2))))).add (((((num 232).mul ((hp.pow 5).mul (hm.pow 1))).neg).add (((num 48).mul (hp.pow 5)).neg)).add (((num 42).mul ((hp.pow 4).mul (hm.pow 3))).add ((num 820).mul ((hp.pow 4).mul (hm.pow 2)))))).add ((((((num 1736).mul ((hp.pow 4).mul (hm.pow 1))).neg).add ((num 320).mul (hp.pow 4))).add ((((num 190).mul ((hp.pow 3).mul (hm.pow 4))).neg).add ((num 642).mul ((hp.pow 3).mul (hm.pow 3))))).add ((((num 2420).mul ((hp.pow 3).mul (hm.pow 2))).add (((num 4960).mul ((hp.pow 3).mul (hm.pow 1))).neg)).add (((num 1600).mul (hp.pow 3)).add ((num 100).mul ((hp.pow 2).mul (hm.pow 5))))))).add (((((((num 638).mul ((hp.pow 2).mul (hm.pow 4))).neg).add ((num 772).mul ((hp.pow 2).mul (hm.pow 3)))).add (((num 3220).mul ((hp.pow 2).mul (hm.pow 2))).add (((num 8096).mul ((hp.pow 2).mul (hm.pow 1))).neg))).add ((((num 3072).mul (hp.pow 2)).add (((num 540).mul ((hp.pow 1).mul (hm.pow 5))).neg)).add ((((num 724).mul ((hp.pow 1).mul (hm.pow 4))).neg).add ((num 1716).mul ((hp.pow 1).mul (hm.pow 3)))))).add (((((num 7520).mul ((hp.pow 1).mul (hm.pow 2))).add (((num 9472).mul ((hp.pow 1).mul (hm.pow 1))).neg)).add (((num 2816).mul (hp.pow 1)).add ((num 680).mul (hm.pow 5)))).add (((((num 1280).mul (hm.pow 4)).neg).add (((num 376).mul (hm.pow 3)).neg)).add (((num 6400).mul (hm.pow 2)).add ((((num 6016).mul (hm.pow 1)).neg).add (num 1024)))))))
  unfold homK2g
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem moveR2g (hp : Reduces O p P) (hm : Reduces O m M) :
    Reduces O (homR2g p m) (homR2g P M) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := (((((((num 1).mul ((hp.pow 8).mul (hm.pow 6))).add (((num 26).mul ((hp.pow 7).mul (hm.pow 6))).neg)).add (((num 4).mul ((hp.pow 7).mul (hm.pow 5))).add ((((num 500).mul ((hp.pow 6).mul (hm.pow 6))).neg).add ((num 236).mul ((hp.pow 6).mul (hm.pow 5)))))).add (((((num 14).mul ((hp.pow 6).mul (hm.pow 4))).neg).add (((num 3368).mul ((hp.pow 5).mul (hm.pow 6))).neg)).add (((num 2120).mul ((hp.pow 5).mul (hm.pow 5))).add ((((num 45).mul ((hp.pow 5).mul (hm.pow 4))).neg).add (((num 36).mul ((hp.pow 5).mul (hm.pow 3))).neg))))).add ((((((num 12080).mul ((hp.pow 4).mul (hm.pow 6))).neg).add ((num 8256).mul ((hp.pow 4).mul (hm.pow 5)))).add (((num 1064).mul ((hp.pow 4).mul (hm.pow 4))).add ((((num 718).mul ((hp.pow 4).mul (hm.pow 3))).neg).add ((num 75).mul ((hp.pow 4).mul (hm.pow 2)))))).add (((((num 25568).mul ((hp.pow 3).mul (hm.pow 6))).neg).add (((num 18016).mul ((hp.pow 3).mul (hm.pow 5))).add ((num 6382).mul ((hp.pow 3).mul (hm.pow 4))))).add ((((num 2506).mul ((hp.pow 3).mul (hm.pow 3))).neg).add ((((num 131).mul ((hp.pow 3).mul (hm.pow 2))).neg).add ((num 20).mul ((hp.pow 3).mul (hm.pow 1)))))))).add (((((((num 32192).mul ((hp.pow 2).mul (hm.pow 6))).neg).add ((num 26176).mul ((hp.pow 2).mul (hm.pow 5)))).add (((num 10356).mul ((hp.pow 2).mul (hm.pow 4))).add ((((num 3580).mul ((hp.pow 2).mul (hm.pow 3))).neg).add (((num 528).mul ((hp.pow 2).mul (hm.pow 2))).neg)))).add ((((num 440).mul ((hp.pow 2).mul (hm.pow 1))).add (((num 50).mul (hp.pow 2)).neg)).add ((((num 22400).mul ((hp.pow 1).mul (hm.pow 6))).neg).add (((num 26624).mul ((hp.pow 1).mul (hm.pow 5))).add ((num 2104).mul ((hp.pow 1).mul (hm.pow 4))))))).add ((((((num 10068).mul ((hp.pow 1).mul (hm.pow 3))).neg).add (((num 2554).mul ((hp.pow 1).mul (hm.pow 2))).neg)).add ((((num 300).mul ((hp.pow 1).mul (hm.pow 1))).neg).add (((num 270).mul (hp.pow 1)).add (((num 6656).mul (hm.pow 6)).neg)))).add ((((num 13824).mul (hm.pow 5)).add ((((num 1568).mul (hm.pow 4)).neg).add (((num 5520).mul (hm.pow 3)).neg))).add (((num 3468).mul (hm.pow 2)).add (((num 1040).mul (hm.pow 1)).add ((num 340).neg)))))))
  unfold homR2g
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

theorem hom_special2g (tr : Transcendental ℂ p)
    (a : homH2g p m=0) (b : homK2g p m=0) : False := by
  have ind : AlgebraicIndependent ℂ (fun _ : Unit => p) :=
    algebraicIndependent_unique_type_iff.mpr tr
  obtain ⟨W,lo,w⟩ := place_center ind (fun _ => 0)
  change ConstantsIn W at lo
  have hp : Reduces W p 0 := by
    rw [← map_zero (putConstant lo)]
    exact lo.shift (w ())
  letI : CharZero (ResidueField W) := lo.characteristic
  have mm : m ∈ W := by
    by_contra out
    have nm : m≠0 := by intro eq;exact out (eq.symm ▸ W.zero_mem)
    obtain ⟨w,one,_,sm⟩ := pole_inverse out
    have hi : Reduces W m⁻¹ 0 := ⟨w,eq_inv_of_mul_eq_one_left one,sm⟩
    have bad := moveR2g hp hi
    rw [hom_rev2g nm a] at bad
    have eq := bad.unique (Reduces.zero W)
    norm_num [homR2g] at eq
  have hm := Reduces.self (⟨m,mm⟩ : W)
  have h0 := moveH2g hp hm
  have k0 := moveK2g hp hm
  change Reduces W (homH2g p m) _ at h0
  change Reduces W (homK2g p m) _ at k0
  rw [a] at h0
  rw [b] at k0
  exact hom_bez2g (h0.unique (Reduces.zero W)) (k0.unique (Reduces.zero W))

end QSR.Integration.Ord.AxisField.Lower
