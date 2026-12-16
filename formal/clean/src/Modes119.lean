import Assembly118
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


/-- The numerator of a first mode and its unscaled derivative are integral. -/
private def Slow119 (h : Ready u m) (O : ValuationSubring K) (Y : K) : Prop :=
  Y ∈ intrinsic h ∧ Y ∈ O ∧ δ Y ∈ O

private theorem const119 (co : ConstantsIn O) (c : ℂ) :
    Slow119 h O (algebraMap ℂ K c) := by
  exact ⟨(intrinsic h).algebraMap_mem _,co _,by rw [Derivation.map_algebraMap]; exact O.zero_mem⟩

private theorem mul119 {h : Ready u m} {x y : K} (p : Slow119 h O x) (q : Slow119 h O y) :
    Slow119 h O (x*y) := by
  refine ⟨mul_mem p.1 q.1,O.mul_mem _ _ p.2.1 q.2.1,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact O.add_mem _ _ (O.mul_mem _ _ p.2.1 q.2.2) (O.mul_mem _ _ q.2.1 p.2.2)

private theorem add119 {h : Ready u m} {x y : K} (p : Slow119 h O x) (q : Slow119 h O y) :
    Slow119 h O (x+y) :=
  ⟨add_mem p.1 q.1,O.add_mem _ _ p.2.1 q.2.1,by rw [map_add]; exact O.add_mem _ _ p.2.2 q.2.2⟩

private theorem quotient119 {Z ρ : K} (nz : Z ≠ 0) (clock : ρ*δ Z=Z) (Y : K) :
    ρ*δ (Y/Z)+Y/Z=ρ*δ Y/Z := by
  rw [deriv_div δ _ _ nz]
  field_simp [nz]
  linear_combination -(Y*Z^2)*clock

private theorem first119 {h : Ready u m} {ρ E G Z Y : K} (nz : Z ≠ 0)
    (mz : Z ∈ intrinsic h) (clock : ρ*δ Z=Z) (iz : Reduces O (1/Z) 0)
    (sr : Reduces O (ρ/E) 0) (rg : Reduces O G 0) (good : Slow119 h O Y) :
    Mode114 h O ρ E G 1 (Y/Z) ∧ Reduces O ((ρ*δ (Y/Z)+Y/Z)/E) 0 := by
  have val : Reduces O (Y/Z) 0 := by
    have q := (Reduces.self (⟨_,good.2.1⟩ : O)).mul iz
    rwa [mul_zero,mul_one_div] at q
  have rate : Reduces O ((ρ*δ (Y/Z)+Y/Z)/E) 0 := by
    have q := (sr.mul (Reduces.self (⟨_,good.2.2⟩ : O))).mul iz
    rw [zero_mul,zero_mul] at q
    rw [quotient119 nz clock]
    convert q using 1
    ring
  refine ⟨⟨div_mem good.1 mz,val,?_⟩,rate⟩
  rw [one_mul,← div_mul_eq_mul_div]
  simpa only [zero_mul] using rate.mul rg

/-- Differentiate nAZ² = a² without differentiating a quotient. -/
private theorem driftN119 {A X Z ρ n a : K}
    (nA : A ≠ 0) (nz : Z ≠ 0) (clock : ρ*δ Z=Z) (da : δ a=0)
    (dA : δ A= -2*X*A) (defn : n*(A*Z^2)=a^2) :
    ρ*δ n+2*n=2*ρ*X*n := by
  have eq := congrArg δ defn
  simp only [pow_two,Derivation.leibniz,smul_eq_mul,da,dA] at eq
  apply mul_right_cancel₀ (mul_ne_zero nA (pow_ne_zero 2 nz))
  linear_combination ρ*eq - 2*n*A*Z*clock

private theorem h2slow119 (co : ConstantsIn O) (ga : Slow119 h O ((k h)⁻¹^2)) :
    Slow119 h O (read55 h r part101H2) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let a := realInclusion m.a
  let c := realInclusion (r.p₂ 2)
  let l := realInclusion m.lam
  have ka : ((k h)^2)⁻¹*(k h)^2=1 :=
    inv_mul_cancel₀ (pow_ne_zero _ (inc_ne (curvature_nonzero h)))
  have good := mul119 (const119 h co (-1/3*(m.a:ℂ)⁻¹)) (add119
    (mul119 (const119 h co (29*(m.a:ℂ)^2)) ga)
    (const119 h co (6*(r.p₂ 2:ℂ)+3*(m.a:ℂ)*(m.lam:ℂ))))
  simp only [map_mul,map_ofNat,map_div₀,map_neg,map_one,map_inv₀,map_add,map_pow] at good
  change Slow119 h O (-((1:ℕ):K)/3*((k h)^2)⁻¹*(a⁻¹*(29*a^2+
    (6*((k h)^2*c)+3*(k h)^2*(a*l)))))
  change Slow119 h O (-1/3*a⁻¹*(29*a^2*(k h)⁻¹^2+(6*c+3*a*l))) at good
  rw [Nat.cast_one]
  convert good using 1
  rw [inv_pow]
  linear_combination (-1/3*a⁻¹*(6*c+3*a*l))*ka

include r in
private theorem slowData119 {co : ConstantsIn O} {v b w : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (hb : Reduces O ((X h)⁻¹/(k h)⁻¹^2) b) (nb : b ≠ 0) :
    let A := (k h)⁻¹^2
    Slow119 h O A ∧ Slow119 h O (W h) ∧ δ A= -2*X h*A := by
  intro A
  have mA : A ∈ intrinsic h :=
    pow_mem (inv_mem (show k h ∈ intrinsic h from (intrinsic_jets h 0).1)) 2
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun j _ => seeds δ _ _ j)
  have mw : W h ∈ intrinsic h := low (first_coords h).2.1
  have dw : δ (W h) ∈ O := by
    have jm := slots81 h r co st tan hw hu nx hb nb 23 (by decide)
    change (k h)⁻¹^0 * η^0 * δ^[1] (j h) ∈ O at jm
    rw [pow_zero,pow_zero,one_mul,one_mul] at jm
    change δ^[1] (W h) ∈ O
    rw [← scaled_rates68]
    exact O.mul_mem _ _ (co _) jm
  have dA : δ A = -2*X h*A := by
    unfold A X
    rw [Derivation.leibniz_pow,Derivation.leibniz_inv]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,div_eq_mul_inv]
    ring
  refine ⟨⟨mA,as_member (st.pow 2),?_⟩,⟨mw,as_member hw,dw⟩,dA⟩
  have rx := hb.inv nb
  rw [inv_div,div_inv_eq_mul] at rx
  rw [dA,mul_assoc,mul_comm (X h)]
  exact O.mul_mem _ _ (neg_mem (natCast_mem O.toSubring 2)) (as_member rx)

theorem modes119 {co : ConstantsIn O} {v b d w t μ : ResidueField O} {i : ℂ}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (_sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let c := algebraMap ℂ K i*a^2*A/Z
    let n := a^2/(A*Z^2)
    let C := 2*ρ*X h/E
    let N := 1+J/Z-a*W h/Z+c
    let I := algebraMap ℂ K i
    Seed110 O ρ E T V U F L G G 0 t 1 → G ≠ 0 → Reduces O (G^2/E) μ →
    Reduces O C 1 →
    N ∈ intrinsic h ∧ C ∈ intrinsic h ∧ Reduces O N 1 ∧
    Reduces O ((ρ*δ N+N-1)/E) 0 ∧ Reduces O ((ρ*δ C+C-1)/E) 0 ∧
    Reduces O ((J/Z)*G/E) 0 ∧
    Mode114 h O ρ E G 1 c ∧ Mode114 h O ρ E G 2 n ∧
    Mode114 h O ρ E G 1 (a*W h/Z) ∧
    Mode114 h O ρ E G 1 (I*a/Z*read55 h r part101H2) ∧
    Mode114 h O ρ E G 1 (a/Z*read55 h r part101H5) := by
  intro a A Z J ρ E T V U F L G c n C N I seed ng _ rc
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,_,nb,nx₀,nd,hb,_,mz,mj,_,nz,nj,rz,rj,_,rate,_⟩ := chart
  change Z ∈ intrinsic h at mz
  change J ∈ intrinsic h at mj
  change Z ≠ 0 at nz
  change J ≠ 0 at nj
  change Reduces O (A*Z) _ at rz
  change Reduces O (A*J) _ at rj
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have nZ₁ : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have nr : ρ ≠ 0 := div_ne_zero nz nZ₁
  have clock : ρ*δ Z=Z := div_mul_cancel₀ _ nZ₁
  have dj : ρ*δ J=T*J := (div_mul_cancel₀ _ nj).symm
  have da : δ a = 0 := Derivation.map_algebraMap δ (m.a:ℂ)
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have unit := mul_ne_zero two_ne_zero nx₀
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have iz : Reduces O (1/Z) 0 := by
    have q := (rA.mul (Reduces.one O)).div rz unit
    rwa [mul_div_mul_left _ _ nA,zero_mul,zero_div] at q
  have jz := rj.div rz unit
  rw [mul_div_mul_left _ _ nA,zero_div] at jz
  have sr : Reduces O (ρ/E) 0 := by
    have q := (two.mul ra).mul iz
    rw [mul_zero,mul_one_div] at q
    unfold E
    rw [div_div_eq_mul_div,mul_div_mul_left _ _ nr]
    exact q
  obtain ⟨ga,gw,dA⟩ := slowData119 h r (co:=co) st tan hw hu nx hb nb
  have ma : Slow119 h O a := const119 h co (m.a:ℂ)
  have ia : Slow119 h O I := const119 h co i
  have ia2 : Slow119 h O (I*a^2) := by
    rw [pow_two]
    exact mul119 ia (mul119 ma ma)
  obtain ⟨mc,dc⟩ := first119 nz mz clock iz sr seed.rg (mul119 ia2 ga)
  obtain ⟨mw,dw⟩ := first119 nz mz clock iz sr seed.rg (mul119 ma gw)
  change Mode114 h O ρ E G 1 c at mc
  change Reduces O ((ρ*δ c+c)/E) 0 at dc
  have nn : Reduces O n 0 := by
    have q := ((ra.pow 2).mul iz).div rz unit
    rw [mul_zero,zero_div] at q
    convert q using 1
    unfold n
    ring
  have je : (J/Z)*G/E=n := by
    unfold G E n
    rw [div_div_eq_mul_div,div_mul_div_comm,div_mul_eq_mul_div,div_div]
    apply (div_eq_div_iff
      (mul_ne_zero (mul_ne_zero nz (mul_ne_zero (mul_ne_zero two_ne_zero nA) nj))
        (mul_ne_zero nr nz)) (mul_ne_zero nA (pow_ne_zero 2 nz))).2
    ring
  have jg : Reduces O ((J/Z)*G/E) 0 := je.symm ▸ nn
  have jrate : Reduces O ((ρ*δ (J/Z)+J/Z)/E) 0 := by
    have q := seed.st.mul jg
    rw [mul_zero,← mul_div_assoc,mul_left_comm,div_mul_cancel₀ _ ng] at q
    rw [quotient119 nz clock,dj]
    convert q using 1
    ring
  have Cdef : C=1+J/Z+4*(a*W h/Z) := by
    have x : Z+J=4*a*(X h-W h) := by
      unfold Z J big95 little95 left95 a
      ring
    unfold C E
    rw [div_div_eq_mul_div,show 2*ρ*X h*(2*a)=ρ*(4*a*X h) by ring,
      mul_div_mul_left _ _ nr]
    field_simp [nz]
    linear_combination -x
  refine ⟨add_mem (sub_mem (add_mem (one_mem _) (div_mem mj mz)) mw.mem) mc.mem,
    ?_,?_,?_,?_,jg,mc,?_,mw,?_,?_⟩
  · rw [Cdef]
    exact add_mem (add_mem (one_mem _) (div_mem mj mz)) (mul_mem (natCast_mem _ 4) mw.mem)
  · unfold N
    simpa only [add_zero,sub_zero] using (((Reduces.one O).add jz).sub mw.red).add mc.red
  · unfold N
    rw [map_add,map_sub,map_add,Derivation.map_one_eq_zero]
    convert (jrate.sub dw).add dc using 1 <;> ring
  · have d4 : δ (4:K)=0 := by simpa only [Nat.cast_ofNat] using δ.map_natCast 4
    rw [Cdef,map_add,map_add,Derivation.map_one_eq_zero,Derivation.leibniz,d4,
      smul_eq_mul,smul_zero,add_zero]
    convert jrate.add (four.mul dw) using 1 <;> ring
  · have id : n*(A*Z^2)=a^2 := div_mul_cancel₀ _ (mul_ne_zero nA (pow_ne_zero 2 nz))
    have d := driftN119 nA nz clock da dA id
    refine ⟨div_mem (pow_mem ma.1 2) (mul_mem ga.1 (pow_mem mz 2)),nn,?_⟩
    rw [d]
    convert (rc.mul nn).mul seed.rg using 1
    · unfold C
      ring
    · ring
  · rw [div_mul_eq_mul_div]
    exact (first119 nz mz clock iz sr seed.rg
      (mul119 (mul119 ia ma) (h2slow119 h r co ga))).1
  · have h5 : Slow119 h O (read55 h r part101H5) := by
      change Slow119 h O (5*read55 h r W74)
      rw [(readS74 h r).2.2.1]
      have five := const119 h co 5
      rw [map_ofNat] at five
      exact mul119 five gw
    rw [div_mul_eq_mul_div]
    exact (first119 nz mz clock iz sr seed.rg (mul119 ma h5)).1



end QSR.Integration.Ord.AxisField.Lower

