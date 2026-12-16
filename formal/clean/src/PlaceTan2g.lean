import DataTan2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 85000

variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
variable {p m : F} {P M : ResidueField O}

private theorem tanMoveH2g (hp : Reduces O p P) (hm : Reduces O m M) :
    Reduces O (tanH2g p m) (tanH2g P M) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 16).mul (hp.pow 5)).add (((num 16).mul ((hp.pow 4).mul (hm.pow 1))).add (((num 512).mul (hp.pow 4)).neg))).add (((num 8).mul ((hp.pow 3).mul (hm.pow 3))).add (((num 168).mul ((hp.pow 3).mul (hm.pow 2))).add (((num 656).mul ((hp.pow 3).mul (hm.pow 1))).neg)))).add (((((num 5120).mul (hp.pow 3)).neg).add ((((num 16).mul ((hp.pow 2).mul (hm.pow 4))).neg).add (((num 64).mul ((hp.pow 2).mul (hm.pow 3))).neg))).add (((num 752).mul ((hp.pow 2).mul (hm.pow 2))).add ((((num 4320).mul ((hp.pow 2).mul (hm.pow 1))).neg).add (((num 17152).mul (hp.pow 2)).neg))))).add (((((num 8).mul ((hp.pow 1).mul (hm.pow 5))).add ((((num 104).mul ((hp.pow 1).mul (hm.pow 4))).neg).add ((num 448).mul ((hp.pow 1).mul (hm.pow 3))))).add ((((num 64).mul ((hp.pow 1).mul (hm.pow 2))).neg).add ((((num 10816).mul ((hp.pow 1).mul (hm.pow 1))).neg).add (((num 24832).mul (hp.pow 1)).neg)))).add (((((num 32).mul (hm.pow 5)).neg).add (((num 576).mul (hm.pow 4)).add ((num 832).mul (hm.pow 3)))).add ((((num 4096).mul (hm.pow 2)).neg).add ((((num 11008).mul (hm.pow 1)).neg).add ((num 13312).neg))))))
  unfold tanH2g
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem tanMoveK2g (hp : Reduces O p P) (hm : Reduces O m M) :
    Reduces O (tanK2g p m) (tanK2g P M) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := (((((((num 64).mul (hp.pow 4)).neg).add ((num 32).mul ((hp.pow 3).mul (hm.pow 2)))).add ((((num 32).mul ((hp.pow 3).mul (hm.pow 1))).neg).add (((num 128).mul (hp.pow 3)).neg))).add (((((num 32).mul ((hp.pow 2).mul (hm.pow 3))).neg).add (((num 368).mul ((hp.pow 2).mul (hm.pow 2))).neg)).add ((((num 928).mul ((hp.pow 2).mul (hm.pow 1))).neg).add ((num 768).mul (hp.pow 2))))).add (((((num 336).mul ((hp.pow 1).mul (hm.pow 3))).add (((num 2080).mul ((hp.pow 1).mul (hm.pow 2))).neg)).add ((((num 2944).mul ((hp.pow 1).mul (hm.pow 1))).neg).add ((num 2560).mul (hp.pow 1)))).add (((((num 256).mul (hm.pow 3)).neg).add (((num 1280).mul (hm.pow 2)).neg)).add ((((num 512).mul (hm.pow 1)).neg).add (num 2048)))))
  unfold tanK2g
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem tanMoveR2g (hp : Reduces O p P) (hm : Reduces O m M) :
    Reduces O (tanR2g p m) (tanR2g P M) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 16).mul ((hp.pow 5).mul (hm.pow 5))).add ((((num 512).mul ((hp.pow 4).mul (hm.pow 5))).neg).add ((num 16).mul ((hp.pow 4).mul (hm.pow 4))))).add ((((num 5120).mul ((hp.pow 3).mul (hm.pow 5))).neg).add ((((num 656).mul ((hp.pow 3).mul (hm.pow 4))).neg).add ((num 168).mul ((hp.pow 3).mul (hm.pow 3)))))).add ((((num 8).mul ((hp.pow 3).mul (hm.pow 2))).add ((((num 17152).mul ((hp.pow 2).mul (hm.pow 5))).neg).add (((num 4320).mul ((hp.pow 2).mul (hm.pow 4))).neg))).add (((num 752).mul ((hp.pow 2).mul (hm.pow 3))).add ((((num 64).mul ((hp.pow 2).mul (hm.pow 2))).neg).add (((num 16).mul ((hp.pow 2).mul (hm.pow 1))).neg))))).add ((((((num 24832).mul ((hp.pow 1).mul (hm.pow 5))).neg).add ((((num 10816).mul ((hp.pow 1).mul (hm.pow 4))).neg).add (((num 64).mul ((hp.pow 1).mul (hm.pow 3))).neg))).add (((num 448).mul ((hp.pow 1).mul (hm.pow 2))).add ((((num 104).mul ((hp.pow 1).mul (hm.pow 1))).neg).add ((num 8).mul (hp.pow 1))))).add (((((num 13312).mul (hm.pow 5)).neg).add ((((num 11008).mul (hm.pow 4)).neg).add (((num 4096).mul (hm.pow 3)).neg))).add (((num 832).mul (hm.pow 2)).add (((num 576).mul (hm.pow 1)).add ((num 32).neg))))))
  unfold tanR2g
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

theorem tan_special2g (tr : Transcendental ℂ p)
    (a : tanH2g p m=0) (b : tanK2g p m=0) : False := by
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
    have bad := tanMoveR2g hp hi
    rw [tan_rev2g nm a] at bad
    have eq := bad.unique (Reduces.zero W)
    norm_num [tanR2g] at eq
  have hm := Reduces.self (⟨m,mm⟩ : W)
  have h0 := tanMoveH2g hp hm
  have k0 := tanMoveK2g hp hm
  change Reduces W (tanH2g p m) _ at h0
  change Reduces W (tanK2g p m) _ at k0
  rw [a] at h0
  rw [b] at k0
  exact tan_bez2g (h0.unique (Reduces.zero W)) (k0.unique (Reduces.zero W))

end QSR.Integration.Ord.AxisField.Lower
