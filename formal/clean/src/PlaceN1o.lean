import ScalarN1o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {F : Type} [Field F] [CharZero F]

noncomputable def revN1o (c u : F) : F := 46336*c^5*u^5 + 80960*c^4*u^5 + 1208320*c^4*u^4 + 378000*c^3*u^5 - 3426048*c^3*u^4 + 13898752*c^3*u^3 + 1191484*c^2*u^5 + 3068544*c^2*u^4 - 81271040*c^2*u^3 + 126709760*c^2*u^2 + 1154342*c*u^5 + 14175280*c*u^4 + 119883968*c*u^3 - 185507840*c*u^2 + 881049600*c*u + 398223*u^5 - 2360232*u^4 + 115247888*u^3 + 1489916160*u^2 + 3602534400*u + 2588672000
theorem bezN1o {u : F} (a : quinticN1o 0 u=0) (b : driftN1o 0 u=0) : False := by
  unfold quinticN1o at a
  unfold driftN1o at b
  have t : (259114207381192459014055388734831242846164587737108:F) = 0 := by
    linear_combination (-12571936489850686682383880613048819625598648320000*u^6 - 21949913303098018168084557193368723355053617971200*u^5 - 13295613788817338120833332114245729382397954140160*u^4 - 3075443806431450589656321085474310998549273605632*u^3 - 165270729324122375497191798699439495410359947680*u^2 + 3765827101413303677579750093820509679720744464*u + 650676147237081883803937464020991361237709996)*a + (462203547420981128028819140185618368588185600*u^4 + 658985124519066137847332097266100021347130880*u^3 + 288127749652091223854677526902180477601971296*u^2 + 29776204964572027951516992205940065856905958*u + 218548119358982012770016476405150343146465)*b
  norm_num at t

variable {O : ValuationSubring F} [CharZero (ResidueField O)] {c u : F} {C U : ResidueField O}

theorem movequinticN1o (hc : Reduces O c C) (hu : Reduces O u U) :
    Reduces O (quinticN1o c u) (quinticN1o C U) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have t := (((((((num 46336).mul (hc.pow 5)).add (((num 1208320).mul (hc.pow 4)).mul (hu.pow 1))).add (((num 80960).mul (hc.pow 4)).add (((num 13898752).mul (hc.pow 3)).mul (hu.pow 2)))).add ((((((num 3426048).mul (hc.pow 3)).mul (hu.pow 1)).neg).add ((num 378000).mul (hc.pow 3))).add ((((num 126709760).mul (hc.pow 2)).mul (hu.pow 3)).add ((((num 81271040).mul (hc.pow 2)).mul (hu.pow 2)).neg)))).add ((((((num 3068544).mul (hc.pow 2)).mul (hu.pow 1)).add ((num 1191484).mul (hc.pow 2))).add ((((num 881049600).mul (hc.pow 1)).mul (hu.pow 4)).add ((((num 185507840).mul (hc.pow 1)).mul (hu.pow 3)).neg))).add (((((num 119883968).mul (hc.pow 1)).mul (hu.pow 2)).add (((num 14175280).mul (hc.pow 1)).mul (hu.pow 1))).add (((num 1154342).mul (hc.pow 1)).add ((num 2588672000).mul (hu.pow 5)))))).add (((((num 3602534400).mul (hu.pow 4)).add ((num 1489916160).mul (hu.pow 3))).add (((num 115247888).mul (hu.pow 2)).add (((num 2360232).mul (hu.pow 1)).neg))).add (num 398223)))
  unfold quinticN1o
  simp only [Nat.cast_one,Nat.cast_ofNat] at t
  convert t using 1 <;> ring

theorem movedriftN1o (hc : Reduces O c C) (hu : Reduces O u U) :
    Reduces O (driftN1o c u) (driftN1o C U) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have t := ((((((((num 48189440).mul (hc.pow 7)).add (((num 2181488640).mul (hc.pow 6)).mul (hu.pow 1))).add (((num 199879680).mul (hc.pow 6)).add (((num 39214006272).mul (hc.pow 5)).mul (hu.pow 2)))).add (((((num 3255388160).mul (hc.pow 5)).mul (hu.pow 1)).add ((num 505440000).mul (hc.pow 5))).add ((((num 414854381568).mul (hc.pow 4)).mul (hu.pow 3)).add ((((num 45300838400).mul (hc.pow 4)).mul (hu.pow 2)).neg)))).add ((((((num 3165843968).mul (hc.pow 4)).mul (hu.pow 1)).add ((num 1262183104).mul (hc.pow 4))).add ((((num 3383609917440).mul (hc.pow 3)).mul (hu.pow 4)).add ((((num 907656962048).mul (hc.pow 3)).mul (hu.pow 3)).neg))).add ((((((num 92106259456).mul (hc.pow 3)).mul (hu.pow 2)).neg).add (((num 21637198464).mul (hc.pow 3)).mul (hu.pow 1))).add (((num 2015936832).mul (hc.pow 3)).add (((num 20615259750400).mul (hc.pow 2)).mul (hu.pow 5)))))).add (((((((num 516092067840).mul (hc.pow 2)).mul (hu.pow 4)).add (((num 282752956416).mul (hc.pow 2)).mul (hu.pow 3))).add ((((num 280596873984).mul (hc.pow 2)).mul (hu.pow 2)).add (((num 30856775936).mul (hc.pow 2)).mul (hu.pow 1)))).add ((((num 1527683976).mul (hc.pow 2)).add (((num 67506536448000).mul (hc.pow 1)).mul (hu.pow 6))).add ((((num 60537677414400).mul (hc.pow 1)).mul (hu.pow 5)).add (((num 17909619712000).mul (hc.pow 1)).mul (hu.pow 4))))).add ((((((num 3532780067328).mul (hc.pow 1)).mul (hu.pow 3)).add (((num 209885200000).mul (hc.pow 1)).mul (hu.pow 2))).add ((((num 9139650128).mul (hc.pow 1)).mul (hu.pow 1)).add ((num 420180488).mul (hc.pow 1)))).add ((((num 70411878400000).mul (hu.pow 7)).add ((num 120534728704000).mul (hu.pow 6))).add (((num 70328804556800).mul (hu.pow 5)).add ((num 14798688440320).mul (hu.pow 4))))))).add ((((num 424772190976).mul (hu.pow 3)).add (((num 23819619712).mul (hu.pow 2)).neg)).add ((num 165216240).mul (hu.pow 1))))
  unfold driftN1o
  simp only [Nat.cast_one,Nat.cast_ofNat] at t
  convert t using 1 <;> ring

theorem moverevN1o (hc : Reduces O c C) (hu : Reduces O u U) :
    Reduces O (revN1o c u) (revN1o C U) := by
  have num (n : ℕ) : Reduces O (n:F) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have t := ((((((((num 46336).mul (hc.pow 5)).mul (hu.pow 5)).add (((num 80960).mul (hc.pow 4)).mul (hu.pow 5))).add ((((num 1208320).mul (hc.pow 4)).mul (hu.pow 4)).add (((num 378000).mul (hc.pow 3)).mul (hu.pow 5)))).add ((((((num 3426048).mul (hc.pow 3)).mul (hu.pow 4)).neg).add (((num 13898752).mul (hc.pow 3)).mul (hu.pow 3))).add ((((num 1191484).mul (hc.pow 2)).mul (hu.pow 5)).add (((num 3068544).mul (hc.pow 2)).mul (hu.pow 4))))).add (((((((num 81271040).mul (hc.pow 2)).mul (hu.pow 3)).neg).add (((num 126709760).mul (hc.pow 2)).mul (hu.pow 2))).add ((((num 1154342).mul (hc.pow 1)).mul (hu.pow 5)).add (((num 14175280).mul (hc.pow 1)).mul (hu.pow 4)))).add (((((num 119883968).mul (hc.pow 1)).mul (hu.pow 3)).add ((((num 185507840).mul (hc.pow 1)).mul (hu.pow 2)).neg)).add ((((num 881049600).mul (hc.pow 1)).mul (hu.pow 1)).add ((num 398223).mul (hu.pow 5)))))).add ((((((num 2360232).mul (hu.pow 4)).neg).add ((num 115247888).mul (hu.pow 3))).add (((num 1489916160).mul (hu.pow 2)).add ((num 3602534400).mul (hu.pow 1)))).add (num 2588672000)))
  unfold revN1o
  simp only [Nat.cast_one,Nat.cast_ofNat] at t
  convert t using 1 <;> ring

theorem placeN1o [Algebra ℂ F] {w : F} (tr : Transcendental ℂ w⁻¹) (k : ℂ)
    (a : quinticN1o (algebraMap ℂ F k*(w⁻¹)^2) u=0)
    (b : driftN1o (algebraMap ℂ F k*(w⁻¹)^2) u=0) : False := by
  have ind : AlgebraicIndependent ℂ (fun _ : Unit => w⁻¹) :=
    algebraicIndependent_unique_type_iff.mpr tr
  obtain ⟨W,lo,t⟩ := place_center ind (fun _ => 0)
  change ConstantsIn W at lo
  letI : CharZero (ResidueField W) := lo.characteristic
  have hw : Reduces W w⁻¹ 0 := by
    rw [←map_zero (putConstant lo)]
    exact lo.shift (t ())
  have hc := (lo.specialize k).mul (hw.pow 2)
  rw [zero_pow (by decide : 2≠0),mul_zero] at hc
  have m : u∈W := by
    by_contra out
    have nu : u≠0 := by intro e;rw [e] at out;exact out W.zero_mem
    obtain ⟨d,one,_,sm⟩ := pole_inverse out
    have hi : Reduces W u⁻¹ 0 := ⟨d,eq_inv_of_mul_eq_one_left one,sm⟩
    have bad := moverevN1o hc hi
    have rev (c : F) : revN1o c u⁻¹=quinticN1o c u/u^5 := by
      unfold revN1o quinticN1o
      apply (eq_div_iff (pow_ne_zero _ nu)).mpr
      linear_combination (46336*c^5*u^4*(u⁻¹)^4 + 46336*c^5*u^3*(u⁻¹)^3 + 46336*c^5*u^2*(u⁻¹)^2 + 46336*c^5*u*(u⁻¹) + 46336*c^5 + 80960*c^4*u^4*(u⁻¹)^4 + 1208320*c^4*u^4*(u⁻¹)^3 + 80960*c^4*u^3*(u⁻¹)^3 + 1208320*c^4*u^3*(u⁻¹)^2 + 80960*c^4*u^2*(u⁻¹)^2 + 1208320*c^4*u^2*(u⁻¹) + 80960*c^4*u*(u⁻¹) + 1208320*c^4*u + 80960*c^4 + 378000*c^3*u^4*(u⁻¹)^4 - 3426048*c^3*u^4*(u⁻¹)^3 + 13898752*c^3*u^4*(u⁻¹)^2 + 378000*c^3*u^3*(u⁻¹)^3 - 3426048*c^3*u^3*(u⁻¹)^2 + 13898752*c^3*u^3*(u⁻¹) + 378000*c^3*u^2*(u⁻¹)^2 - 3426048*c^3*u^2*(u⁻¹) + 13898752*c^3*u^2 + 378000*c^3*u*(u⁻¹) - 3426048*c^3*u + 378000*c^3 + 1191484*c^2*u^4*(u⁻¹)^4 + 3068544*c^2*u^4*(u⁻¹)^3 - 81271040*c^2*u^4*(u⁻¹)^2 + 126709760*c^2*u^4*(u⁻¹) + 1191484*c^2*u^3*(u⁻¹)^3 + 3068544*c^2*u^3*(u⁻¹)^2 - 81271040*c^2*u^3*(u⁻¹) + 126709760*c^2*u^3 + 1191484*c^2*u^2*(u⁻¹)^2 + 3068544*c^2*u^2*(u⁻¹) - 81271040*c^2*u^2 + 1191484*c^2*u*(u⁻¹) + 3068544*c^2*u + 1191484*c^2 + 1154342*c*u^4*(u⁻¹)^4 + 14175280*c*u^4*(u⁻¹)^3 + 119883968*c*u^4*(u⁻¹)^2 - 185507840*c*u^4*(u⁻¹) + 881049600*c*u^4 + 1154342*c*u^3*(u⁻¹)^3 + 14175280*c*u^3*(u⁻¹)^2 + 119883968*c*u^3*(u⁻¹) - 185507840*c*u^3 + 1154342*c*u^2*(u⁻¹)^2 + 14175280*c*u^2*(u⁻¹) + 119883968*c*u^2 + 1154342*c*u*(u⁻¹) + 14175280*c*u + 1154342*c + 398223*u^4*(u⁻¹)^4 - 2360232*u^4*(u⁻¹)^3 + 115247888*u^4*(u⁻¹)^2 + 1489916160*u^4*(u⁻¹) + 3602534400*u^4 + 398223*u^3*(u⁻¹)^3 - 2360232*u^3*(u⁻¹)^2 + 115247888*u^3*(u⁻¹) + 1489916160*u^3 + 398223*u^2*(u⁻¹)^2 - 2360232*u^2*(u⁻¹) + 115247888*u^2 + 398223*u*(u⁻¹) - 2360232*u + 398223)*mul_inv_cancel₀ nu
    rw [rev,a,zero_div] at bad
    have eq := bad.unique (Reduces.zero W)
    norm_num [revN1o] at eq
  have hu := Reduces.self (⟨u,m⟩:W)
  have fa := movequinticN1o hc hu
  have fb := movedriftN1o hc hu
  change Reduces W (quinticN1o _ u) _ at fa
  change Reduces W (driftN1o _ u) _ at fb
  rw [a] at fa
  rw [b] at fb
  exact bezN1o (fa.unique (Reduces.zero W)) (fb.unique (Reduces.zero W))

end QSR.Integration.Ord.AxisField.Lower
