import PhysicalBHg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgB FastHgB.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}

noncomputable def profile7 (m : Mark Ω B Ψ) (r : Remaining) (w : ℂ) : Params :=
  ⟨gaugeB m w,gaugeD m r w,gaugeN m r w⟩

structure Run (h : Ready u m) (O : ValuationSubring K) (s : K) (w : ℂ)
    (q : Params) (Z : K) (Xv Tv : ℕ → K) : Prop where
  co : ConstantsIn O
  sn : s≠0
  sm : Reduces O s 0
  ms : s∈intrinsic h
  nw : w≠0
  mz : Z∈intrinsic h
  mx : ∀ j, Xv j∈intrinsic h
  mt : ∀ j, Tv j∈intrinsic h
  rz : Reduces O Z (putConstant co 1)
  rx : Reduces O (Xv 0) (putConstant co (7/16))
  rt : Reduces O (Tv 0) (putConstant co 1)
  ds : δ s= -c w*Xv 0*s
  dz : δ Z=c w*(force.atK q s-Z^2-2*s*Tv 0)
  dx : ∀ j, δ (Xv j)=c w*Xv (j+1)
  dt : ∀ j, δ (Tv j)=c w*(Tv (j+1)-Xv 0*Tv j)

variable {s Z : K} {q : Params} {Xv Tv : ℕ → K}

theorem Run.mem (f : Run h O s w q Z Xv Tv) (a : Curve) : a.atK q s∈intrinsic h := by
  have v (e : Expr68) : e.read (point q s)∈intrinsic h := by
    induction e with
    | atom j =>
      change point q s j∈intrinsic h
      unfold point
      split_ifs <;> first | exact f.ms | exact (intrinsic h).algebraMap_mem _ | exact one_mem _
    | lit n => exact natCast_mem _ n
    | neg _ a => exact neg_mem a
    | add _ _ a b => exact add_mem a b
    | mul _ _ a b => exact mul_mem a b
    | pow _ n a => exact pow_mem a _
  exact div_mem (v _) (natCast_mem _ _)

theorem Run.frame (f : Run h O s w q Z Xv Tv) : Frame O s (point q s) :=
  point_frame q f.co f.sn f.sm

theorem diffX (h : Ready u m) (w : ℂ) (j : ℕ) (nw : w≠0) :
    δ (axisX h w j) = c w * axisX h w (j+1) := by
  have nz : c w≠0 := (map_ne_zero _).mpr nw
  have a : δ (c w)=0 := Derivation.map_algebraMap δ w
  unfold axisX
  rw [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,
    smul_eq_mul,Derivation.leibniz_pow,a,smul_zero,nsmul_zero,mul_zero,mul_zero,zero_add,
    Function.iterate_succ_apply']
  field_simp
  ring

theorem diffT (h : Ready u m) (w t : ℂ) (j : ℕ) (nw : w≠0) :
    δ (axisT h w t j) = c w*(axisT h w t (j+1)-axisX h w 0*axisT h w t j) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nz : c w≠0 := (map_ne_zero _).mpr nw
  have a (v : ℂ) : δ (c v)=0 := Derivation.map_algebraMap δ v
  have y : δ (32:K)=0 := by simpa only [c,map_ofNat] using a 32
  have f (n : ℕ) : axisT h w t n*(c w)^n*k h=32*c t*δ^[n] (torque h) := by
    unfold axisT
    rw [div_mul_cancel₀ _ (pow_ne_zero n nz),mul_assoc _ (_ / _),div_mul_cancel₀ _ nk]
  have z := congrArg (fun u : K=>δ u) (f j)
  simp only [Derivation.leibniz,smul_eq_mul,Derivation.leibniz_pow,
    a,y,mul_zero,nsmul_zero,zero_add,add_zero] at z
  have d := f (j+1)
  rw [pow_succ,Function.iterate_succ_apply'] at d
  have x : axisX h w 0*c w*k h=δ (k h) := by
    unfold axisX X
    rw [pow_one,Function.iterate_zero_apply,div_mul_cancel₀ _ nz,div_mul_cancel₀ _ nk]
  apply mul_right_cancel₀ nk
  apply mul_right_cancel₀ (pow_ne_zero j nz)
  rw [←x] at z
  linear_combination z-d

theorem diffS (h : Ready u m) (w t : ℂ) (nw : w≠0) :
    δ (axisS h w t)= -c w*axisX h w 0*axisS h w t := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nz : c w≠0 := (map_ne_zero _).mpr nw
  have a (v : ℂ) : δ (c v)=0 := Derivation.map_algebraMap δ v
  unfold axisS axisX X
  simp only [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,Derivation.leibniz_inv,a,
    mul_zero,add_zero,Function.iterate_zero_apply,pow_one]
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower.FastHhB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgB FastHgB.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
theorem force_eq (q : Params) (s : K) :
    force.atK q s=1+(973477692574153088/857461764032775)*s^2+1024*c q.B*s^4 := by
  change (((857461764032775:ℕ):K)+s^2*(((973477692574153088:ℕ):K)+
    ((878040846369561600:ℕ):K)*(c q.B*s^2)))/((857461764032775:ℕ):K)=_
  simp only [Nat.cast_ofNat]
  ring

theorem diffZ (g : FastTc.Seven h r O w x t) (lab : FixedHg m r) :
    δ (axisZ h w)=c w*(force.atK (profile7 m r w) (axisS h w t)-
                       (axisZ h w)^2-2*axisS h w t*axisT h w t 0) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nw : c w≠0 := (map_ne_zero _).mpr g.nw
  have na : c m.a≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have id : c w^2 = -q68 h := by
    unfold c q68
    rw [←map_pow,g.sq,map_mul,map_neg,neg_mul]
  have dw : δ (W h) = c m.a*c m.lam/k h^2-(c m.a)^2/k h^4-
      2*(c m.a*torque h/k h^2)+c w^2-W h^2 := by
    rw [id]
    change δ (W h) = realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
      2*(realInclusion m.a*torque h/k h^2)+ -q68 h-W h^2
    have law : δ (W h)+q68 h+W h^2= realInclusion m.a*realInclusion m.lam/k h^2-
      (realInclusion m.a)^2/k h^4-2*(realInclusion m.a*torque h/k h^2) := shear_law h
    linear_combination law
  have a (v : ℂ) : δ (c v)=0 := Derivation.map_algebraMap δ v
  have t2 : c t^2=1/32 := by
    unfold c;rw [←map_pow,g.e,map_div₀,map_one,map_ofNat]
  have sa : axisS h w t=c t*c m.a/(c w)^2/k h := by
    unfold axisS c;rw [map_div₀,map_mul,map_pow]
  have sa2 : (axisS h w t)^2=1/32*(c m.a)^2/(c w)^4/k h^2 := by
    rw [sa,div_pow,div_pow,mul_pow,t2,←pow_mul]
  have sY : axisS h w t *axisT h w t 0 = c m.a*torque h/(c w)^2/k h^2 := by
    have y := chart_t g 0
    rw [pow_zero,mul_one,Function.iterate_zero_apply] at y
    rw [sa]
    calc
      _ = c m.a*(axisT h w t 0*c t)/(c w)^2/k h := by ring
      _ = _ := by rw [y];ring
  have cB : c (profile7 m r w).B= -(c w)^6/(c m.a)^2 := by
    change c (gaugeB m w)=_
    unfold c gaugeB;rw [map_div₀,map_neg,map_pow,map_pow]
  have cl : c m.lam=30421177892942284*c m.a/(857461764032775*(c w)^2) := by
    unfold c
    rw [(FastHgB.constants g lab).2.1,map_div₀,map_mul,map_mul,map_pow,map_ofNat,map_ofNat]
  rw [force_eq,show (axisS h w t)^4=((axisS h w t)^2)^2 from (pow_mul _ 2 2),sa2,cB,mul_assoc 2,sY]
  unfold axisZ
  rw [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,
    smul_eq_mul,a,mul_zero,mul_zero,zero_add,dw,cl]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  have hw := mul_inv_cancel₀ nw
  have ha := mul_inv_cancel₀ na
  have hw7 : (c w*(c w)⁻¹)^7=1 := by rw [hw,one_pow]
  have ha2 : (c m.a*(c m.a)⁻¹)^2=1 := by rw [ha,one_pow]
  linear_combination
    ((c w)⁻¹*(c m.a)^4*(c m.a)⁻¹^2*(k h)⁻¹^4)*hw7+
    ((c w)⁻¹*(c m.a)^2*(k h)⁻¹^4)*ha2+
    (2*torque h*(c w)⁻¹*c m.a*(k h)⁻¹^2-
      (30421177892942284/857461764032775)*(c w)⁻¹^3*(c m.a)^2*(k h)⁻¹^2+
      (c w)⁻¹*(W h)^2+c w)*hw

end QSR.Integration.Ord.AxisField.Lower.FastHhB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgB FastHgB.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
theorem structure_of_seven (g : FastTc.Seven h r O w x t) (lab : FixedHg m r) :
    Run h O (axisS h w t) w (profile7 m r w) (axisZ h w) (axisX h w) (axisT h w t) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ns : c (t*m.a/w^2)≠0 := (map_ne_zero _).mpr (div_ne_zero
    (mul_ne_zero g.nt (Complex.ofReal_ne_zero.mpr m.a_ne)) (pow_ne_zero _ g.nw))
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mw := l (first_coords h).2.1
  have c0 (a : ℂ) : c a∈intrinsic h := (intrinsic h).algebraMap_mem _
  have ms : Reduces O (k h)⁻¹ 0 := (small_iff (inv_ne_zero nk)).mpr
    (by rw [inv_inv];exact g.st.base.out)
  have mi (a : K) (ma : a∈intrinsic h) (j : ℕ) : δ^[j] a∈intrinsic h := by
    induction j with
    | zero => exact ma
    | succ j b => rw [Function.iterate_succ_apply'];exact intrinsic_stable h _ b
  refine ⟨g.co,div_ne_zero ns nk,?_,div_mem (c0 _) mk,g.nw,div_mem mw (c0 _),
    fun j=>div_mem (mi _ mx j) (pow_mem (c0 _) _),
    fun j=>div_mem (mul_mem (mul_mem (show (32:K)∈intrinsic h from
      by simpa only [map_ofNat,c] using c0 32) (c0 _))
      (div_mem (mi _ (torsion_mem h) j) mk)) (pow_mem (c0 _) _),
    ?_,?_,?_,diffS h w t g.nw,diffZ g lab,fun j=>diffX h w j g.nw,fun j=>diffT h w t j g.nw⟩
  · unfold axisS
    rw [div_eq_mul_inv,mul_comm]
    exact smulW1f ms (g.co _)
  · have z := g.st.base.shear.div (g.co.specialize w) g.st.base.nw
    rw [div_self g.st.base.nw,←map_one (putConstant g.co)] at z
    exact z
  · have z := g.st.rx.div (g.co.specialize w) g.st.base.nw
    rw [←map_div₀,show x/w=7/16 by rw [g.scale,mul_div_cancel_right₀ _ g.nw]] at z
    unfold axisX
    rw [Function.iterate_zero_apply,pow_one]
    exact z
  · have z := (g.co.specialize (32*t)).mul g.st.rt
    rw [←map_mul,show (32:ℂ)*t*t=1 by rw [mul_assoc,←pow_two,g.e];norm_num] at z
    rw [map_mul,map_ofNat] at z
    unfold axisT
    rw [Function.iterate_zero_apply,pow_zero,div_one]
    exact z
end QSR.Integration.Ord.AxisField.Lower.FastHhB
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhB
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgB FastHgB.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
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

theorem sign (g : FastTc.Seven h r O w x t) (mz : z∈intrinsic h) (iz : z∈O) (nz : z≠0)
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

theorem slope4 (g : FastTc.Seven h r O w x t) (sn : s≠0) (ms : s∈intrinsic h)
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

end QSR.Integration.Ord.AxisField.Lower.FastHhB
end
