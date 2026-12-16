import ExtraCoordsG109
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 47000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


noncomputable def lowG109 : Term55 :=
  .add (.add (.mul part101G0 (pair97 false 0 0)) (.mul part101G1 (pair97 false 0 1)))
    (.add (.add (.mul part101G2 (pair97 false 0 2)) (.mul part101G4 (pair97 false 1 1)))
      (.add (.mul part101G6 (pair97 true 0 1)) (.mul part101G7 (pair97 true 0 2))))


private noncomputable def mainG109a : Term55 :=
  .div (.sub (.neg (.mul (.lit 4) (.pow (vec97 1).2 2)))
      (.mul (.lit 8) (.mul (vec97 0).2 (vec97 2).2))) (.pow (.atom 2) 2)

private noncomputable def mainG109b : Term55 :=
  .div (.mul (.lit 10) (.mul (vec97 0).2 (vec97 1).2)) (.pow (.atom 2) 2)

private theorem costG109a :
    check81 4 2 (runCode (.sub part101G0 mainG109a)) = true := by decide +kernel
private theorem costG109b :
    check81 4 1 (runCode (.sub part101G1 mainG109b)) = true := by decide +kernel
private theorem costG109c :
    check81 4 1 (runCode part101G6) = true := by decide +kernel
private theorem costG109d :
    check81 4 0 (runCode part101G7) = true := by decide +kernel

private theorem extraAdjustG109 {a ρ Z : K} (D W : K) (nr : ρ ≠ 0) (nZ : Z ≠ 0) :
    2*a*(ρ^3*W/D/Z)/(ρ*Z/(2*a)) = 4*a^2*(ρ^2*W/Z^2/D) := by
  rw [div_div_eq_mul_div,div_eq_iff (mul_ne_zero nr nZ)]
  have eq : ρ^2*W/Z^2/D*(ρ*Z) = ρ^3*W/D/Z := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    rw [show ρ^2*W*(ρ*Z) = ρ^3*W*Z by ring,pow_two Z,mul_div_mul_right _ _ nZ]
    ring
  rw [mul_assoc (4*a^2),eq]
  ring

private theorem sumG109 {F : Type} [Field F] [CharZero F] {a i : F}
    (na : a ≠ 0) (ii : i^2 = -1) :
    -1 = 4*a^2*((-4*(-i/2)^2/a^2)*1+(10*(-i/2)*(-i/2)/a^2)*(1/2)) := by
  rw [show -4*(-i/2)^2=1 by linear_combination -ii,
      show 10*(-i/2)*(-i/2)= -5/2 by linear_combination 5*ii/2]
  field_simp [na]
  ring

theorem extraG109 {co : ConstantsIn O} {v b d w : ResidueField O} {i : ℂ}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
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
    let D := disc94 h r
    let I := algebraMap ℂ K i;
    E ≠ 0 → Reduces O E 0 → Reduces O T 0 → Reduces O V 0 → Reduces O U 0 →
    Reduces O (2*a*(ρ^3*read55 h r lowG109/D/Z)/E) (-1) := by
  intro a A Z J ρ E T V U D I ne _ rt rv ru
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨low,bd,pr⟩ := unitsG109 h r st tan hw hu nx sm chart
  obtain ⟨ii,_,_,nx',nd,_,_,_,_,fac,nZ,nJ,rZ,rJ,_,rate,_⟩ := chart
  let i₀ := putConstant co i
  let a₀ := putConstant co (m.a:ℂ)
  have ri : Reduces O I i₀ := co.specialize _
  have ra : Reduces O a a₀ := co.specialize _
  have na : a₀ ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ni : I^2 = -1 := by unfold I; rw [←map_pow,ii,map_neg,map_one]
  have ni₀ : i₀^2 = -1 := by unfold i₀; rw [←map_pow,ii,map_neg,map_one]
  have one := Reduces.one O
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have ten : Reduces O 10 10 := by simpa only [map_ofNat] using co.specialize (10:ℂ)
  change Z*J=D at fac
  change Z ≠ 0 at nZ
  change J ≠ 0 at nJ
  have nr : ρ ≠ 0 := left_ne_zero_of_mul (div_ne_zero_iff.mp ne).1
  have nz₁ : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have rat : Reduces O (J/Z) 0 := by
    have q := rJ.div rZ (mul_ne_zero two_ne_zero nx')
    have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero nk)),zero_div] at q
    exact q
  let x := fun n : ℕ => ρ^n*δ^[n] Z/Z
  let y := fun n : ℕ => ρ^n*δ^[n] J/J
  have x0 : Reduces O (x 0) 1 := by simpa only [x,pow_zero,one_mul,
    Function.iterate_zero_apply,div_self nZ] using one
  have y0 : Reduces O (y 0) 1 := by simpa only [y,pow_zero,one_mul,
    Function.iterate_zero_apply,div_self nJ] using one
  have x1 : Reduces O (x 1) 1 := by
    change Reduces O (ρ^1*δ Z/Z) 1
    rw [pow_one,show ρ*δ Z=Z from div_mul_cancel₀ _ nz₁,div_self nZ]
    exact one
  have y1 : Reduces O (y 1) 0 := by
    change Reduces O (ρ^1*δ J/J) 0
    rw [pow_one]; exact rt
  have x2 : Reduces O (x 2) 0 := rv
  have y2 : Reduces O (y 2) 0 := ru
  have vert (n : ℕ) {u v : ResidueField O} (rx : Reduces O (x n) u)
      (ry : Reduces O (y n) v) :
      Reduces O (ρ^n*read55 h r (vec97 n).2/Z) (-i₀/2*u) := by
    have q := (ri.neg.div two two_ne_zero).mul (rx.sub (ry.mul rat))
    rw [mul_zero,sub_zero] at q
    have sh : read55 h r (vec97 n).2 = -I/2*(δ^[n] Z-δ^[n] J) := by
      rw [(split_vec97 h r i n).1,(split_vec97 h r i n).2]
      unfold I at ni ⊢
      linear_combination read55 h r (vec97 n).2*ni
    unfold x y at q
    rw [← mul_div_assoc (_/J),div_mul_cancel₀ _ nJ] at q
    rw [sh]
    convert q using 1
    ring
  have dot (n l : ℕ) {u v w q : ResidueField O} (rn : Reduces O (x n) u)
      (sn : Reduces O (y n) v) (rl : Reduces O (x l) w) (sl : Reduces O (y l) q) :
      Reduces O (ρ^(n+l)*read55 h r (pair97 false n l)/D) ((u*q+w*v)/2) := by
    have res := ((rn.mul sl).add (rl.mul sn)).div two two_ne_zero
    convert res using 1
    apply (eq_div_iff two_ne_zero).mpr
    rw [mul_comm _ (2:K),← fac,← mul_div_assoc,mul_left_comm (2:K),
      (split_pair97 h r ii n l).1,pow_add]
    unfold x y Z J
    ring
  have v₀ := vert 0 x0 y0
  have v₁ := vert 1 x1 y1
  have v₂ := vert 2 x2 y2
  rw [pow_zero,one_mul,mul_one] at v₀
  rw [pow_one,mul_one] at v₁
  rw [mul_zero] at v₂
  have d₀₀ : Reduces O (read55 h r (pair97 false 0 0)/D) 1 := by
    change Reduces O (D/D) 1
    rw [← fac,div_self (mul_ne_zero nZ nJ)]
    exact one
  have d₀₁ : Reduces O (ρ*read55 h r (pair97 false 0 1)/D) (1/2) := by
    simpa using dot 0 1 x0 y0 x1 y1
  have d₀₂ : Reduces O (ρ^2*read55 h r (pair97 false 0 2)/D) 0 := by
    simpa using dot 0 2 x0 y0 x2 y2
  have d₁₁ : Reduces O (ρ^2*read55 h r (pair97 false 1 1)/D) 0 := by
    simpa using dot 1 1 x1 y1 x1 y1
  have r₀ : Reduces O (ρ^2*read55 h r part101G0/Z^2) (-4*(-i₀/2)^2/a₀^2) := by
    have q := low 2 _ costG109a
    change Reduces O (ρ^2*(read55 h r part101G0 -
      (-(4*read55 h r (vec97 1).2^2) - 8*(read55 h r (vec97 0).2*read55 h r (vec97 2).2))/a^2)/Z^2) 0 at q
    have adm := (((four.mul (v₁.pow 2)).neg.sub (eight.mul (v₀.mul v₂))).div
      (ra.pow 2) (pow_ne_zero 2 na))
    convert q.add adm using 1 <;> ring
  have r₁ : Reduces O (ρ*read55 h r part101G1/Z^2) (10*(-i₀/2)*(-i₀/2)/a₀^2) := by
    have q := low 1 _ costG109b
    rw [pow_one] at q
    change Reduces O (ρ*(read55 h r part101G1 -
      10*(read55 h r (vec97 0).2*read55 h r (vec97 1).2)/a^2)/Z^2) 0 at q
    have adm := ((ten.mul v₀).mul v₁).div (ra.pow 2) (pow_ne_zero 2 na)
    convert q.add adm using 1 <;> ring
  have bound (p : Term55) (ok : check106 4 0 (runCode p)=true) :
      read55 h r p/Z^2 ∈ O := by simpa only [pow_zero,one_mul] using bd 0 p ok
  have r₂ := Reduces.self (⟨_,bound _ bound106G2⟩ : O)
  have r₄ := Reduces.self (⟨_,bound _ bound106G4⟩ : O)
  have r₆ := low 1 _ costG109c
  have r₇ := low 0 _ costG109d
  have w₁ := Reduces.self (⟨_,pr true 0 1⟩ : O)
  have w₂ := Reduces.self (⟨_,pr true 0 2⟩ : O)
  have rest := ((r₂.mul d₀₂).add (r₄.mul d₁₁)).add ((r₆.mul w₁).add (r₇.mul w₂))
  simp only [mul_zero,zero_mul,add_zero] at rest
  have out := (four.mul (ra.pow 2)).mul (((r₀.mul d₀₀).add (r₁.mul d₀₁)).add rest)
  rw [add_zero] at out
  unfold E
  rw [extraAdjustG109 D _ nr nZ,sumG109 na ni₀]
  convert out using 1
  have add (u v : Term55) : read55 h r (.add u v) = read55 h r u + read55 h r v := rfl
  have mul (u v : Term55) : read55 h r (.mul u v) = read55 h r u * read55 h r v := rfl
  simp only [lowG109,add,mul]
  dsimp only [ρ,Z,D]
  ring

end QSR.Integration.Ord.AxisField.Lower
