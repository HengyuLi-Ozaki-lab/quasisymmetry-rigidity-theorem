import ReadPW0j
import ReadHW0j
import PoleAlgW0j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 340000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
variable {x y b R : ResidueField O}
variable {η: K}

theorem poleW0j (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (out : W h∉O) :
    Reduces O (η*W h) (-R) ∧ Reduces O (η*δ (W h)/W h) R ∧
    Reduces O (δ (W h)/(W h)^2) (-1) ∧ Reduces O (η^2*U h) 0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let s := (W h)⁻¹
  have nw : W h≠0 := by intro z;exact out (z.symm ▸ O.zero_mem)
  obtain ⟨w,one,_,f⟩ := pole_inverse out
  have hs : Reduces O s 0 := ⟨w,eq_inv_of_mul_eq_one_left one,f⟩
  have ns : s≠0 := inv_ne_zero nw
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw := low (first_coords h).2.1
  have ms : s∈intrinsic h := inv_mem mw
  obtain ⟨y,dy⟩ : ∃ y, Reduces O (η*δ (W h)/W h) y := ⟨_,Reduces.self (⟨_,g.log _ mw⟩:O)⟩
  have ds : Reduces O (η*δ s/s) (-y) := logInvW1jS nw dy
  have py := g.strict _ ms ns hs _ ds
  rw [neg_neg] at py
  have nx : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  have ne := g.ne
  have cmp : η*W h∈O := by
    by_contra bad
    obtain ⟨a,u,_,v⟩ := pole_inverse bad
    have tiny : Reduces O (s/η) 0 := by
      refine ⟨a,?_,v⟩
      rw [eq_inv_of_mul_eq_one_left u,mul_inv,div_eq_mul_inv,mul_comm]
    have scale (z:K) (iz : η*z∈O) : Reduces O (s*z) 0 := by
      have t := smulW1f tiny iz
      rw [←mul_assoc,div_mul_cancel₀ _ ne] at t
      exact t
    have still : Still75 h O s := fun z mz iz => scale _ (as_member (g.still _ mz iz))
    have de := smulW1f tiny (as_member ds)
    rw [show s/η*(η*δ s/s)=δ s by field_simp;ring] at de
    have wh := smulW1f tiny (as_member dy)
    rw [show s/η*(η*δ (W h)/W h)=s*δ (W h)/W h by field_simp;ring] at wh
    have hw : Reduces O (s*W h) 1 := by rw [show s*W h=1 from inv_mul_cancel₀ nw];exact Reduces.one O
    have q : InputsW0j h O s 0 0 0 1 :=
      ⟨g.co,g.st,out,hs,ns,ms,still,by rwa [neg_zero],scale _ (as_member nx),hw,wh⟩
    have fail := readPW0j r rows q
    norm_num at fail
  obtain ⟨b,hb⟩ : ∃ b, Reduces O (η*W h) b := ⟨_,Reduces.self (⟨_,cmp⟩:O)⟩
  have q : InputsW0j h O η R 1 y b := ⟨g.co,g.st,out,g.te,g.ne,g.me,g.still,g.de,nx,hb,dy⟩
  have nb := nonzeroPW0j g.pos py (readPW0j r rows q)
  have dz := g.still _ (mul_mem g.me mw) cmp
  have diff := (g.de.add dy).mul hb
  rw [show (δ η+η*δ (W h)/W h)*(η*W h)=η*δ (η*W h) by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul];field_simp;ring] at diff
  have yy := (mul_eq_zero.mp (diff.unique dz)).resolve_right nb
  have ye : y=R := by linear_combination yy
  subst y
  have be := residueHW0j g.pos nb (readHW0j r rows q)
  subst b
  have shi := dy.div hb nb
  rw [show η*δ (W h)/W h/(η*W h)=δ (W h)/(W h)^2 by field_simp;ring,
    div_neg,div_self (nonzeroIW1i g.pos)] at shi
  refine ⟨hb,dy,shi,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,top⟩ := dataW0j q
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [V76,neg_add_cancel,mul_zero,
    show (k h)⁻¹^2*η^2*((k h)^2*S74 h)=η^2*S74 h by field_simp;ring] at top
  have ra := g.co.specialize (m.a:ℂ)
  have rz := g.co.specialize (m.lam:ℂ)
  have r₁ := (ra.mul rz).mul (g.st.pow 2)
  have r₂ := (ra.pow 2).mul (g.st.pow 4)
  have tiny : Reduces O (realInclusion m.a*realInclusion m.lam/k h^2 - (realInclusion m.a)^2/k h^4) 0 := by
    simpa only [inv_pow,← div_eq_mul_inv,zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 4 ≠ 0),mul_zero,sub_zero] using r₁.sub r₂
  have val := ssubW1f (smulW1f (by simpa using g.te.pow 2 : Reduces O (η^2) 0) (as_member tiny)) top
  have id : η^2*(realInclusion m.a*realInclusion m.lam/k h^2 - (realInclusion m.a)^2/k h^4) -
      η^2*S74 h = 2*(η^2*U h) := by
    have law := shear_law h
    change δ (W h)+realInclusion m.a*realInclusion m.b+W h^2 =
      realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-2*U h at law
    rw [S74,show q68 h = realInclusion m.a*realInclusion m.b from rfl]
    linear_combination -η^2*law
  rw [id] at val
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have ans := val.div two two_ne_zero
  rwa [mul_div_cancel_left₀ _ two_ne_zero,zero_div] at ans

end QSR.Integration.Ord.AxisField.Lower
