import DeltaGg


noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGh
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg FastGg.Taylor
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}

variable {s y z : K}
abbrev tiny4 (O : ValuationSubring K) (s y : K) := Reduces O (y/s^4) 0

theorem upper (O : ValuationSubring K) (x y : K) :
    ∃ z : K, (z=x ∨ z=y) ∧ (z=0 → x=0 ∧ y=0) ∧ x/z∈O ∧ y/z∈O := by
  by_cases nx : x=0
  · subst x
    refine ⟨y,Or.inr rfl,fun h=>⟨rfl,h⟩,by rw [zero_div];exact O.zero_mem,?_⟩
    by_cases ny : y=0
    · rw [ny,zero_div];exact O.zero_mem
    rw [div_self ny];exact O.one_mem
  by_cases ny : y=0
  · subst y
    exact ⟨x,Or.inl rfl,fun h=>False.elim (nx h),by rw [div_self nx];exact O.one_mem,
      by rw [zero_div];exact O.zero_mem⟩
  rcases O.mem_or_inv_mem (x/y) with t|t
  · exact ⟨y,Or.inr rfl,fun h=>False.elim (ny h),t,by rw [div_self ny];exact O.one_mem⟩
  · rw [inv_div] at t
    exact ⟨x,Or.inl rfl,fun h=>False.elim (nx h),by rw [div_self nx];exact O.one_mem,t⟩

theorem leading (O : ValuationSubring K) (s a b c : K)
    (n : ¬ (tiny4 O s a ∧ tiny4 O s b ∧ tiny4 O s c)) :
    ∃ v : K, (v=a ∨ v=b ∨ v=c) ∧ v≠0 ∧ a/v∈O ∧ b/v∈O ∧ c/v∈O ∧ s^4/v∈O := by
  obtain ⟨y,y0,e,m1,m2⟩ := upper O a b
  obtain ⟨v,v0,f,m3,m4⟩ := upper O y c
  have sm0 : tiny4 O s 0 := by unfold tiny4;rw [zero_div];exact Reduces.zero O
  have nv : v≠0 := by
    intro z
    obtain ⟨hy,hc⟩ := f z
    obtain ⟨ha,hb⟩ := e hy
    exact n ⟨ha.symm ▸ sm0,hb.symm ▸ sm0,hc.symm ▸ sm0⟩
  have small (i : K) (m : i/v∈O) (s0 : tiny4 O s v) : tiny4 O s i := by
    unfold tiny4 at *
    convert smulW1f s0 m using 1
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ nv]
  have go (i : K) (nz : y=0 → i=0) (m : i/y∈O) : i/v∈O := by
    by_cases z : y=0
    · rw [nz z,zero_div];exact O.zero_mem
    simpa only [←mul_div_assoc,div_mul_cancel₀ _ z] using O.toSubring.mul_mem m m3
  have ma := go a (fun h=>(e h).1) m1
  have mb := go b (fun h=>(e h).2) m2
  refine ⟨v,by rcases v0 with e|e;rw [e];tauto;exact Or.inr (Or.inr e),nv,ma,mb,m4,?_⟩
  by_contra t
  have vs : tiny4 O s v := by
    have ns : s≠0 := by
      intro z
      rw [z,zero_pow (by decide : 4≠0),zero_div] at t
      exact t O.zero_mem
    apply (small_iff (div_ne_zero nv (pow_ne_zero _ ns))).mpr
    rwa [inv_div]
  exact n ⟨small a ma vs,small b mb vs,small c m4 vs⟩

theorem sign (g : FastGf.Seven h r O w x t) (mz : z∈intrinsic h) (iz : z∈O) (nz : z≠0)
    [CharZero (ResidueField O)] {q : ℚ}
    (dz : Reduces O (δ z/z) ((q:ResidueField O)*putConstant g.co x)) : q≤0 := by
  by_cases a : Reduces O z 0
  · obtain ⟨p,hp,b⟩ := g.st.base.strict mz nz a dz g.st.rx
    have e : q= -p := by exact_mod_cast mul_right_cancel₀ g.nx b
    linarith
  have j : z⁻¹∈O := by simpa only [small_iff nz,not_not] using a
  have u := smulW1f (g.st.base.still _ mz iz) j
  rw [div_eq_mul_inv] at dz
  have v : q=0 := by exact_mod_cast (mul_eq_zero.mp (dz.unique u)).resolve_right g.nx
  exact v.le

theorem slope4 (g : FastGf.Seven h r O w x t) (sn : s≠0) (ms : s∈intrinsic h)
    (ds : δ s/s= -X h)
    (mz : z∈intrinsic h) (nz : z≠0) (sz : Reduces O z 0) (m4 : s^4/z∈O) :
    ∃ d : ℚ, 0<d ∧ d≤4 ∧ Reduces O (δ z/z) (putConstant g.co (-(d:ℂ)*x)) ∧
      (d<2 → Reduces O (s^2/z) 0) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have rz := g.st.base.tng.2.2.1 _ mz
  rw [one_mul] at rz
  have v := Reduces.self (⟨_,rz⟩:O)
  obtain ⟨d,pos,eq⟩ := g.st.base.strict mz nz sz v g.st.rx
  rw [eq] at v
  have dr : Reduces O (δ s/s) (-(putConstant g.co x)) := ds.symm ▸ g.st.rx.neg
  have lo : Reduces O (δ (s^4/z)/(s^4/z)) (((d-4:ℚ):ResidueField O)*putConstant g.co x) := by
    have e : δ (s^4/z)/(s^4/z)=4*(δ s/s)-δ z/z := by
      rw [div_eq_mul_inv (s^4) z,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow,
        nsmul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,smul_eq_mul]
      norm_num
      field_simp
      ring
    rw [e]
    convert ((num O 4).mul dr).sub v using 1
    push_cast;ring
  have bd := sign g (div_mem (pow_mem ms 4) mz) m4 (div_ne_zero (pow_ne_zero _ sn) nz) lo
  refine ⟨d,pos,by linarith,by rw [map_mul,map_neg,map_ratCast];exact v,?_⟩
  intro small
  apply (small_iff (div_ne_zero (pow_ne_zero _ sn) nz)).mpr
  rw [inv_div]
  intro f
  have hi : Reduces O (δ (z/s^2)/(z/s^2)) (((2-d:ℚ):ResidueField O)*putConstant g.co x) := by
    have e : δ (z/s^2)/(z/s^2)=δ z/z-2*(δ s/s) := by
      rw [div_eq_mul_inv z (s^2),Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,
        smul_eq_mul,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
      norm_num
      field_simp
      ring
    rw [e]
    convert v.sub ((num O 2).mul dr) using 1
    push_cast;ring
  have bad := sign g (div_mem mz (pow_mem ms 2)) f (div_ne_zero nz (pow_ne_zero _ sn)) hi
  linarith

end QSR.Integration.Ord.AxisField.Lower.FastGh
