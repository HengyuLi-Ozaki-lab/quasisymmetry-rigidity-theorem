import ReadAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

/- Same construction as OriginAG.prepareAG with its two hidden coordinates exposed. -/
theorem prepareMore (r : Remaining) (co : ConstantsIn O) (g : Tangent69 h O η)
    (hx : η*X h=1) (hw : W h∈O) (ht : Reduces O (η*k h^2) t) (nt : t≠0)
    (sq : s^2= -4*(m.a:ℂ)^2) (mz : z2g h s∈intrinsic h) (nz : z2g h s≠0)
    (az : Reduces O (η*z2g h s) 0) (sz : Reduces O (z2g h s)⁻¹ 0) :
    δ (W h) ∈ O ∧ ∃ σ, FitsAG h O r η σ ∧
      σ 10=η^2*δ (X h) ∧ σ 11=η^3*δ (δ (X h)) ∧ σ 12=η^4*δ (δ (δ (X h))) ∧
      signForm2j.eval σ=algebraMap ℂ K s ∧ σ 9=η*z2g h s ∧ σ 13=(z2g h s)⁻¹ ∧ σ 15=1 ∧ σ 16=(z2g h s)⁻¹*η*δ (z2g h s) ∧
      σ 17=(z2g h s)⁻¹*η^2*δ (δ (z2g h s)) ∧ σ 18=(z2g h s)⁻¹*η^3*δ (δ (δ (z2g h s))) ∧
      σ 0=algebraMap ℂ K (s/(2*(m.a:ℂ))) ∧ σ 19=δ (W h) := by
  let z := z2g h s
  let a := realInclusion m.a
  let A := algebraMap ℂ K s
  let j := s/(2*(m.a:ℂ))
  let ii := algebraMap ℂ K j
  have na : (m.a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr m.a_ne
  have sj : j^2= -1 := by
    unfold j
    rw [div_pow,sq,mul_pow]
    field_simp
    <;> ring
  have si : ii^2= -1 := by unfold ii; rw [←map_pow,sj,map_neg,map_one]
  have v : 2*a*ii=A := by
    have hj : 2*(m.a:ℂ)*j=s := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero na)
    have h' := congrArg (algebraMap ℂ K) hj
    rw [map_mul,map_mul,map_ofNat] at h'
    exact h'
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := lo (first_coords h).2.2.2
  have mw := lo (first_coords h).2.1
  have me := as_member g.tiny
  have mc : q68 h ∈ O := O.toSubring.mul_mem (co _) (co _)
  have ie : η*y2g h∈O := by
    have eq : η*y2g h=η*z + A*(1-η*W h) := by
      dsimp only [z,z2g,x2g,A]
      linear_combination (algebraMap ℂ K s)*hx
    rw [eq]
    exact O.toSubring.add_mem (as_member az)
      (O.toSubring.mul_mem (co s) (O.toSubring.sub_mem O.one_mem (O.toSubring.mul_mem me hw)))
  have inv := as_member (ht.inv nt)
  have idw : δ (W h)∈O := by
    have eq : δ (W h)=(η*y2g h)*(η*k h^2)⁻¹-W h^2-q68 h := by
      have nk : k h≠0 := inc_ne (curvature_nonzero h)
      have ne := g.ne
      unfold y2g S74
      field_simp
      ring
    rw [eq]
    exact O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.mul_mem ie inv) (O.pow_mem hw 2)) mc
  obtain ⟨iw1,iw2,_⟩ := enter2j g (intrinsic_stable h _ mw) idw
  have zz : z⁻¹*z=1 := inv_mul_cancel₀ nz
  have zm : z⁻¹*z∈O := by rw [zz];exact O.one_mem
  have za := mult_jet70 h g mz zm
  have iz1 : z⁻¹*η*δ z∈O := by simpa only [pow_one] using za 1
  have iz2 : z⁻¹*η^2*δ (δ z)∈O := za 2
  have iz3 : z⁻¹*η^3*δ (δ (δ z))∈O := za 3
  have hx' := mult_jet70 h g mx g.x
  have x1 : η^2*δ (X h)∈O := by simpa only [pow_one,←pow_two] using hx' 1
  have x2 : η^3*δ (δ (X h))∈O := by simpa only [←pow_succ'] using hx' 2
  have x3 : η^4*δ (δ (δ (X h)))∈O := by simpa only [←pow_succ'] using hx' 3
  let σ := slotsHW1j ii (W h) a (realInclusion m.b) (realInclusion m.lam)
    (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (η*z) (η^2*δ (X h)) (η^3*δ (δ (X h))) (η^4*δ (δ (δ (X h)))) z⁻¹ (η*k h^2)
    1 (z⁻¹*η*δ z) (z⁻¹*η^2*δ (δ z)) (z⁻¹*η^3*δ (δ (δ z)))
    (δ (W h)) (η*δ (δ (W h))) (η^2*δ (δ (δ (W h)))) η η η η
  have mem : ∀ i, σ i∈O :=
    memSlotsHW1j (co j) hw (co _) (co _) (co _) (co _) (co _) (co _) (co _) (as_member az)
      x1 x2 x3 (as_member sz) (as_member ht) O.one_mem iz1 iz2 iz3 idw iw1 iw2 me me me me
  have side : Side138 O σ := ⟨mem,si,mul_ne_zero g.ne nz,inv_ne_zero nz,sz,az⟩
  have hη : σ 9*σ 13=η := mul_inv_cancel_right₀ nz η
  have sg : signForm2j.eval σ=A := by rw [signForm2j_eval];exact v
  have x0 : x0AG.eval σ=η^1*x2g h := by
    rw [x0AG_eval,hη,pow_one,x2g,mul_sub,hx]
    rfl
  have y1 : x1AG.eval σ=η^2*δ (x2g h) := by
    rw [x1AG_eval,hη,x2g,map_sub,mul_sub]
    rfl
  have y2 : x2AG.eval σ=η^3*δ (δ (x2g h)) := by
    rw [x2AG_eval,hη,x2g,map_sub,map_sub,mul_sub]
    change η^3*δ (δ (X h))-η^2*(η*δ (δ (W h)))=_
    ring
  have y3 : x3AG.eval σ=η^4*δ (δ (δ (x2g h))) := by
    rw [x3AG_eval,hη,x2g,map_sub,map_sub,map_sub,mul_sub]
    change η^4*δ (δ (δ (X h)))-η^2*(η^2*δ (δ (δ (W h))))=_
    ring
  have e0 : A*x2g h+z=y2g h := add_sub_cancel _ _
  have aux {b c d : K} (e : A*b+c=d) : A*δ b+δ c=δ d := by
    rw [←e,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show δ A=0 from Derivation.map_algebraMap _ _,mul_zero,add_zero]
  have e1 := aux e0
  have e2 := aux e1
  have e3 := aux e2
  refine ⟨idw,σ,?_,rfl,rfl,rfl,sg,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨side,hη,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,x0,y1,y2,y3,?_,?_,?_,?_⟩
  · rw [v0AG_eval,sg,x0,←e0]
    change A*(η^1*x2g h)+(η*z)*1=_
    ring
  · rw [v1AG_eval,sg,y1,←e1]
    change A*(η^2*δ (x2g h))+(η*z)*(z⁻¹*η*δ z)=_
    have zn : z≠0 := nz
    field_simp
    <;> ring
  · rw [v2AG_eval,sg,y2,←e2]
    change A*(η^3*δ (δ (x2g h)))+(η*z)*(z⁻¹*η^2*δ (δ z))=_
    have zn : z≠0 := nz
    field_simp
    <;> ring
  · rw [v3AG_eval,sg,y3,←e3]
    change A*(η^4*δ (δ (δ (x2g h))))+(η*z)*(z⁻¹*η^3*δ (δ (δ z)))=_
    have zn : z≠0 := nz
    field_simp
    <;> ring


end QSR.Integration.Ord.AxisField.Lower.OriginAS
