import Final0ac
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Small0af
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r TraceGa FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e : K} {R b p : ResidueField O}

structure Place (h : Ready u m) (O : ValuationSubring K) (η : K) (ν : ℚ) : Prop where
  co : ConstantsIn O
  hk : Reduces O (k h) 0
  me : η∈intrinsic h
  ne : η≠0
  te : Reduces O η 0
  se : Reduces O (η*(k h)⁻¹^2) 0
  de : Reduces O (δ η) (-1)
  lg : LogW1e h O η
  still : Still75 h O η
  strict : ∀ z∈intrinsic h, z≠0 → Reduces O z 0 → ∀ t, Reduces O (η*δ z/z) t → PosIW1i (-t)
  hw : Reduces O (η*W h) 0
  hx : Reduces O (η*X h) (-ν)
  pos : 0<ν
  lt : ν<1/2
  pole : δ (k h^2)∉O
  my : mass h∈O

theorem clock {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (co : ConstantsIn O) (ik : Reduces O (k h) 0)
    (my : mass h∈O) (out : δ (k h^2)∉O) : ∃ η ν, Place h O η ν := by
  letI : CharZero (ResidueField O) := co.characteristic
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nk' := inv_ne_zero nk
  have pole := (small_iff nk).mp ik
  have nd : δ (k h^2)≠0 := fun z => out (z.symm ▸ O.zero_mem)
  have v : δ (k h^2)=2*k h*δ (k h) := by
    rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have dk : δ (k h)≠0 := fun z => nd (by rw [v,z,mul_zero])
  let x := -(k h/δ (k h))
  have nx : x≠0 := neg_ne_zero.mpr (div_ne_zero nk dk)
  have mem : x∈intrinsic h := neg_mem (div_mem mk (intrinsic_stable h _ mk))
  have lgx : x*δ (k h)/k h= -1 := by unfold x;field_simp;ring
  have inv : x * δ ((k h)⁻¹)/(k h)⁻¹=1 := by
    rw [Derivation.leibniz_inv,smul_eq_mul]
    unfold x
    field_simp
    ring
  have sim : Reduces O (x*(k h)⁻¹^2) 0 := by
    have b : Reduces O (δ (k h^2))⁻¹ 0 :=
      (small_iff (inv_ne_zero nd)).mpr (by rwa [inv_inv])
    convert smulW1f b (intCast_mem O.toSubring (-2)) using 1
    rw [v]
    unfold x
    push_cast
    field_simp
    ring
  have sx : Reduces O x 0 := by
    convert smulW1f sim (O.pow_mem (as_member ik) 2) using 1
    field_simp
  obtain ⟨lg,all⟩ := pole_clockW0 gen rank co (inv_mem mk) pole (show x*δ ((k h)⁻¹)/(k h)⁻¹∈O by
    rw [inv];exact O.one_mem)
  have inc0 (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : z ∈ O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact co c
  have de (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : Reduces O (x * δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have dt : Reduces O (x*δ (((k h)⁻¹)⁻¹)/((k h)⁻¹)⁻¹) (-1) := by
    rw [inv_inv,lgx]
    exact (Reduces.one O).neg
  have fin := pole_finiteW0 gen rank co (inv_mem mk) pole
  have sl (z : K) (hz : z∈intrinsic h) (n₀ : z≠0) (sz : Reduces O z 0)
      (t : ResidueField O) (rt : Reduces O (x*δ z/z) t) : PosIW1i (-t) :=
    posIW1i (strictSlopeW1i (D:=δ) fin.1 fin.2.1 inc0 (inv_ne_zero nk')
      (by rwa [inv_inv]) rfl de lg all dt hz n₀ sz rt)
  obtain ⟨b,hb⟩ : ∃ b, Reduces O (x*δ x/x) b := ⟨_,Reduces.self (⟨_,lg _ mem⟩:O)⟩
  obtain ⟨a,ha,ea⟩ := sl _ mem nx sx _ hb
  have aa : 2<a := by
    have ds : Reduces O (x*δ (x*(k h)⁻¹^2)/(x*(k h)⁻¹^2)) (b+2) := by
      have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
      convert hb.add two using 1
      have prod (u v : K) (nu : u≠0) (nv : v≠0) :
          u*δ (u*v^2)/(u*v^2)=u*δ u/u+2*(u*δ v/v) := by
        rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,
          smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
        field_simp
        ring
      rw [prod x (k h)⁻¹ nx nk',inv,mul_one]
    obtain ⟨d,hd,ed⟩ := sl _ (mul_mem mem (pow_mem (inv_mem mk) 2))
      (mul_ne_zero nx (pow_ne_zero _ nk')) sim _ ds
    have e : ((a-2-d:ℚ):ResidueField O)=0 := by
      push_cast
      linear_combination ed-ea
    have q := Rat.cast_eq_zero.mp e
    linarith
  let c := a⁻¹
  have hc : 0<c := inv_pos.mpr ha
  have cc : Reduces O (c:K) (c:ResidueField O) := by simpa only [map_ratCast] using co.specialize (c:ℂ)
  have nc : (c:K)≠0 := Rat.cast_ne_zero.mpr hc.ne'
  have dc : δ (c:K)=0 := by
    simpa only [map_ratCast] using Derivation.map_algebraMap δ (c:ℂ)
  have mc : (c:K)∈intrinsic h := by simpa only [map_ratCast] using (intrinsic h).algebraMap_mem (c:ℂ)
  have mt := as_member cc
  have tt := smulW1f sx mt
  have st := smulW1f sim mt
  rw [mul_right_comm x] at st
  refine ⟨x*(c:K),c,co,ik,mul_mem mem mc,mul_ne_zero nx nc,tt,st,?_,?_,?_,?_,?_,?_,hc,?_,out,my⟩
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dc,mul_zero,zero_add]
    rw [mul_div_cancel_left₀ _ nx] at hb
    convert cc.mul hb using 1
    rw [show b= -(a:ResidueField O) by rw [←ea,neg_neg]]
    unfold c
    rw [Rat.cast_inv,mul_neg,inv_mul_cancel₀ (Rat.cast_ne_zero.mpr ha.ne')]
  · intro z mz
    rw [mul_right_comm,mul_div_right_comm]
    exact O.toSubring.mul_mem (lg _ mz) mt
  · intro z mz iz
    rw [mul_right_comm]
    exact smulW1f (all _ mz iz) mt
  · intro z mz nz sz v hv
    obtain ⟨t,ht⟩ : ∃ t, Reduces O (x*δ z/z) t := ⟨_,Reduces.self (⟨_,lg _ mz⟩:O)⟩
    obtain ⟨d,hd,ed⟩ := sl _ mz nz sz _ ht
    rw [mul_right_comm,mul_div_right_comm] at hv
    refine ⟨d*c,mul_pos hd hc,?_⟩
    rw [hv.unique (ht.mul cc),←neg_mul,ed,Rat.cast_mul]
  · convert smulW1f st my using 1
    unfold mass
    field_simp
    ring
  · rw [mul_right_comm,show x*X h= -1 by unfold X;rw [←mul_div_assoc,lgx]]
    simpa only [neg_mul,one_mul] using ((Reduces.one O).neg.mul cc)
  · unfold c
    rw [inv_eq_one_div,div_lt_div_iff₀ ha (by norm_num)]
    linarith

end QSR.Integration.Ord.AxisField.Lower.Small0af
