import ValuesW1l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l : K} {X Y Z : ResidueField O}

noncomputable def LoweringW1l (O : ValuationSubring K) (x y z : K) : Prop :=
  (x=0 → y=0 → Reduces O (face0W1l x y z/z) 0) ∧
  ∀ l : K, l≠0 → (l=x ∨ l=y) → x/l∈O → y/l∈O →
    (z/l^4∉O → Reduces O (face0W1l x y z/z) 0) ∧
    (z/l^4∈O → Reduces O (face0W1l x y z/l^4) 0 ∧
      Reduces O (face1W1l x y z/l^5) 0 ∧ Reduces O (face2W1l x y z/l^6) 0)

theorem contradictW1l (co : ConstantsIn O) (nz : z≠0) (test : LoweringW1l O x y z)
    (nl : l≠0) (w : l=x ∨ l=y) (hx : Reduces O (x/l) X) (hy : Reduces O (y/l) Y)
    (nontr : X≠0 ∨ Y≠0) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨u,v⟩ := test.2 l nl w (as_member hx) (as_member hy)
  by_cases eq : z/l^4∈O
  · obtain ⟨p,q,r⟩ := v eq
    rw [scale0W1l nl] at p
    rw [scale1W1l nl] at q
    rw [scale2W1l nl] at r
    have hz : Reduces O (z/l^4) _ := Reduces.self (⟨_,eq⟩:O)
    obtain ⟨a,b,_⟩ := ruleW1l ((val0W1l hx hy hz).unique p) ((val1W1l hx hy hz).unique q)
      ((val2W1l hx hy hz).unique r)
    exact nontr.elim (· a) (· b)
  obtain ⟨c,one,_,s⟩ := pole_inverse eq
  have sm : Reduces O (l^4/z) 0 := by
    rw [←inv_div]
    exact ⟨c,eq_inv_of_mul_eq_one_left one,s⟩
  have t : Reduces O (10:K) 10 := by simpa only [map_ofNat] using co.specialize (10:ℂ)
  have vv := ((val0W1l hx hy (Reduces.zero O)).mul sm).sub t
  have bad : Reduces O (face0W1l x y z/z) (-10) := by
    have id := scale0W1l (x:=x) (y:=y) (z:=0) nl
    rw [zero_div] at id
    rw [← id, mul_zero,zero_sub] at vv
    convert vv using 1
    unfold face0W1l
    field_simp <;> ring
  exact (show (-10:ResidueField O)≠0 by norm_num) (bad.unique (u eq))

theorem noBoundsW1l (co : ConstantsIn O) (nz : z≠0) : ¬LoweringW1l O x y z := by
  letI : CharZero (ResidueField O) := co.characteristic
  intro t
  have left (nx : x≠0) (hy : y/x∈O) : False :=
    contradictW1l co nz t nx (.inl rfl) (by rw [div_self nx];exact Reduces.one O)
      (Reduces.self (⟨_,hy⟩:O)) (.inl one_ne_zero)
  have right (ny : y≠0) (hx : x/y∈O) : False :=
    contradictW1l co nz t ny (.inr rfl) (Reduces.self (⟨_,hx⟩:O))
      (by rw [div_self ny];exact Reduces.one O) (.inr one_ne_zero)
  by_cases nx : x=0
  · by_cases ny : y=0
    · have b := t.1 nx ny
      have u : Reduces O (10:K) 10 := by simpa only [map_ofNat] using co.specialize (10:ℂ)
      rw [nx,ny,show face0W1l 0 0 z/z= -10 by unfold face0W1l;field_simp] at b
      exact (show (-10:ResidueField O)≠0 by norm_num) (u.neg.unique b)
    exact right ny (by rw [nx,zero_div];exact O.zero_mem)
  by_cases ny : y=0
  · exact left nx (by rw [ny,zero_div];exact O.zero_mem)
  rcases O.mem_or_inv_mem (y/x) with a|a
  · exact left nx a
  rw [inv_div] at a
  exact right ny a

end QSR.Integration.Ord.AxisField.Lower
