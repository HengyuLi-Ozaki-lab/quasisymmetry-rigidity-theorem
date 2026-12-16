import DefsTi
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi
open QSR.Target QSR.LocalJet Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b c : ℂ}
open FastGe Normal0as
variable {z x : K}
variable {j : ℕ} {a d t : ResidueField O}

theorem recover (g : Clock (intrinsic h) O s D)
    (mx : x∈intrinsic h) (mz : z∈intrinsic h) (nz : z≠0)
    (rx : Reduces O x 0) (rz : Reduces O (s*D z/z) t) (nt : t≠0)
    (r : Reduces O (s*D x/z) d) : Reduces O (x/z) (d/t) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have mem : x/z∈O := by
    by_contra bad
    have nx : x≠0 := by
      intro eq
      rw [eq,zero_div] at bad
      exact bad O.zero_mem
    have u : Reduces O (z/x) 0 := (small_iff (div_ne_zero nz nx)).mpr (by rwa [inv_div])
    have v : Reduces O (s*D x/x) 0 := by
      have q := r.mul u
      rw [mul_zero] at q
      convert q using 1
      field_simp
    exact nonzeroIW1i (g.strict _ mx nx rx 0 v) rfl
  obtain ⟨b,p⟩ : ∃ b, Reduces O (x/z) b := ⟨_,Reduces.self (⟨_,mem⟩:O)⟩
  have z0 := g.still _ (div_mem mx mz) mem
  have eq : d-b*t=0 := by
    refine (r.sub (p.mul rz)).unique ?_
    convert z0 using 1
    rw [div_eq_mul_inv x z,Derivation.leibniz,Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [div_eq_iff nt |>.mpr (sub_eq_zero.mp eq)]
  exact p

theorem drop_of_pos (g : Clock (intrinsic h) O s D)
    (mx : x∈intrinsic h) (nx : x≠0) (f : Reduces O (s*D x/x) t)
    (pos : PosIW1i t) : Reduces O x 0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_contra bad
  have mem : x⁻¹∈O := Classical.byContradiction fun e => bad ((small_iff nx).mpr e)
  by_cases sm : Reduces O x⁻¹ 0
  · have v : Reduces O (s*D x⁻¹/x⁻¹) (-t) := by
      convert f.neg using 1
      rw [Derivation.leibniz_inv,smul_eq_mul];field_simp;ring
    have neg := g.strict _ (inv_mem mx) (inv_ne_zero nx) sm _ v
    obtain ⟨a,ha,ea⟩ := pos
    obtain ⟨b,hb,eb⟩ := neg
    have h1 : ((a+b:ℚ):ResidueField O)=0 := by push_cast;rw [←ea,←eb];ring
    exact Rat.cast_ne_zero.mpr (show a+b≠0 by positivity) h1
  have v : x∈O := by
    by_contra n
    exact sm ((small_iff (inv_ne_zero nx)).mpr (by rwa [inv_inv]))
  have z := smulW1f (g.still _ mx v) mem
  rw [←div_eq_mul_inv] at z
  exact nonzeroIW1i pos (f.unique z)

theorem mulRate (nx : x≠0) (nz : z≠0)
    (u : Reduces O (s*D x/x) a) (v : Reduces O (s*D z/z) d) :
    Reduces O (s*D (x*z)/(x*z)) (a+d) := by
  convert u.add v using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul];field_simp;ring

theorem divRate (nx : x≠0) (nz : z≠0)
    (u : Reduces O (s*D x/x) a) (v : Reduces O (s*D z/z) d) :
    Reduces O (s*D (x/z)/(x/z)) (a-d) := by
  convert u.sub v using 1
  rw [div_eq_mul_inv x z,Derivation.leibniz,Derivation.leibniz_inv]
  simp only [smul_eq_mul];field_simp;ring

theorem baseRate (g : Clock (intrinsic h) O s D) : Reduces O (s*D s/s) 1 := by
  rw [g.ds,mul_one,div_self g.ns]
  exact Reduces.one O

theorem alphaRate (p : Probe (intrinsic h) O s D j z t) :
    Reduces O (s*D (s^j*z)/(s^j*z)) t := by
  have a : Reduces O (s*D (s^j)/s^j) (j:ResidueField O) := by
    rw [Derivation.leibniz_pow,smul_eq_mul,p.ds,mul_one]
    have v : s*((j:K)*s^(j-1))/s^j=j := by
      rw [mul_left_comm,←pow_succ',Nat.sub_add_cancel p.pos,mul_div_cancel_right₀ _ (pow_ne_zero _ p.ns)]
    rw [nsmul_eq_mul,v]
    simpa only [map_natCast] using p.co.specialize (j:ℂ)
  simpa only [add_sub_cancel] using mulRate (pow_ne_zero _ p.ns) p.nz a p.rate

end QSR.Integration.Ord.AxisField.Lower.ReadingTi
