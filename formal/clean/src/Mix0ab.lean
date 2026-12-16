import Final0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Faint0ab
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 190000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
variable {x y b R z : ResidueField O}

structure Test (h : Ready u m) (O : ValuationSubring K) (e : K)
    (R x y b : ResidueField O) : Prop where
  co : ConstantsIn O
  se : Reduces O (e*(k h)⁻¹^2) 0
  ss : Reduces O ((W h)⁻¹*(k h)⁻¹^2) 0
  out : W h ∉ O
  te : Reduces O e 0
  ne : e≠0
  me : e∈intrinsic h
  still : Still75 h O e
  de : Reduces O (δ e) (-R)
  hx : Reduces O (e*X h) x
  hw : Reduces O (e*W h) b
  slope : Reduces O (e*δ (W h)/W h) y

theorem thirdmem (g : Test h O e R x y b)
    {γ v : K} (mg : γ∈intrinsic h) (ng : γ≠0) (mv : v∈intrinsic h)
    {L : ResidueField O} (dg : Reduces O (e*δ γ/γ) (-L))
    (vz : Reduces O (γ*v) z) :
    Reduces O (γ*e*δ v) (L*z) ∧ Reduces O (γ*e^2*δ (δ v)) ((L+R)*L*z) ∧
    γ*e^3*δ (δ (δ v))∈O := by
  obtain ⟨p,q⟩ := jet2W1i h g.still g.me g.ne mg ng mv g.de dg vz
  have d : Reduces O (e*δ (γ*e)/(γ*e)) (-(L+R)) := by
    rw [neg_add]
    convert dg.add g.de using 1
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    have ne := g.ne
    field_simp
    ring
  have r := (jet2W1i h g.still g.me g.ne (mul_mem mg g.me)
    (mul_ne_zero ng g.ne) (intrinsic_stable h _ mv) g.de d p).2
  refine ⟨p,q,?_⟩
  rw [show γ*e^3=γ*e*e^2 by ring]
  exact as_member r

theorem data (g : Test h O e R x y b) :
    let t := (k h)⁻¹
    let s := (W h)⁻¹
    let μ := t^2*e*s
    let a := R+y+2*x
    t*k h∈O ∧ Reduces O s 0 ∧ e^2*δ (X h)∈O ∧ e^3*δ (δ (X h))∈O ∧
    e^4*δ (δ (δ (X h)))∈O ∧
    Reduces O (μ*V76 h) (b+y) ∧
    Reduces O (μ*e*δ (V76 h)) (a*(b+y)) ∧
    Reduces O (μ*e^2*δ (δ (V76 h))) ((a+R)*a*(b+y)) ∧
    μ*e^3*δ (δ (δ (V76 h)))∈O ∧ Reduces O (t^2*e^2*V76 h) (b*(b+y)) := by
  intro t s μ a
  have nw : W h ≠ 0 := by intro z;exact g.out (z.symm ▸ O.zero_mem)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  obtain ⟨w,f,_,sr⟩ := pole_inverse g.out
  have hs : Reduces O s 0 := ⟨w,eq_inv_of_mul_eq_one_left f,sr⟩
  have ne := g.ne
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have me := g.me
  have mx := low (first_coords h).2.2.2
  have mw := low (first_coords h).2.1
  have mk := low (first_coords h).1
  have de : Reduces O (e*δ e/e) (-R) := by rw [mul_div_cancel_left₀ _ ne];exact g.de
  obtain ⟨d,f₀,h₀⟩ := thirdmem g me ne mx de g.hx
  rw [←sq] at d
  rw [←pow_succ'] at f₀ h₀
  have mμ : μ∈intrinsic h := mul_mem (mul_mem (pow_mem (inv_mem mk) 2) me) (inv_mem mw)
  have nμ : μ≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (inv_ne_zero nk)) ne) (inv_ne_zero nw)
  have dm : Reduces O (e*δ μ/μ) (-a) := by
    convert ((g.de.sub g.slope).sub (g.hx.add g.hx)) using 1
    · unfold μ t s X
      rw [Derivation.leibniz,Derivation.leibniz,Derivation.leibniz_pow,
        Derivation.leibniz_inv,Derivation.leibniz_inv]
      simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
      field_simp
      ring_nf
      field_simp
      ring
    · unfold a
      ring
  have cq : q68 h∈O := O.toSubring.mul_mem (g.co _) (g.co _)
  have add := (g.hw.add g.slope).add (smulW1f (smulW1f g.te (as_member hs)) cq)
  rw [add_zero] at add
  have vz : Reduces O (μ*V76 h) (b+y) := by
    convert add using 1
    unfold μ t s V76 S74
    field_simp
    ring
  obtain ⟨p,q,r⟩ := thirdmem g mμ nμ vmemW1i dm vz
  have tk : t*k h∈O := by rw [show t*k h=1 from inv_mul_cancel₀ nk];exact O.one_mem
  refine ⟨tk,hs,as_member d,as_member f₀,h₀,vz,p,q,r,?_⟩
  convert g.hw.mul vz using 1
  unfold μ s
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower.Faint0ab
