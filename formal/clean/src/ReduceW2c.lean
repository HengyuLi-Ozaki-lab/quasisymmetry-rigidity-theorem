import DataW2c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 85000000
set_option maxRecDepth 45000

variable {F : Type} [Field F] [Algebra ℂ F] {O : ValuationSubring F}
    {r c : F} {u v : ResidueField O}

private theorem auxRedW2c (_co : ConstantsIn O)
    (hr : Reduces O r u) (hc : Reduces O c v) :
    Reduces O (auxW2c r c) (auxW2c u v) := by
  have num (n:ℕ) : Reduces O (n:F) (n:ResidueField O) :=
    ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 1).mul ((hr.pow 3).mul (hc.pow 6))).add ((num 64).mul ((hr.pow 4).mul (hc.pow 5)))).add (((num 34).mul ((hr.pow 3).mul (hc.pow 5))).add (((num 384).mul ((hr.pow 4).mul (hc.pow 4))).add (((num 77).mul ((hr.pow 3).mul (hc.pow 4))).neg)))).add (((((num 77).mul ((hr.pow 2).mul (hc.pow 4))).neg).add ((num 608).mul ((hr.pow 4).mul (hc.pow 3)))).add ((((num 1390).mul ((hr.pow 3).mul (hc.pow 3))).neg).add ((((num 286).mul ((hr.pow 2).mul (hc.pow 3))).neg).add ((num 96).mul ((hr.pow 4).mul (hc.pow 2))))))).add ((((((num 2716).mul ((hr.pow 3).mul (hc.pow 2))).neg).add ((num 1020).mul ((hr.pow 2).mul (hc.pow 2)))).add (((num 136).mul ((hr.pow 1).mul (hc.pow 2))).add (((num 4).mul ((hr.pow 4).mul (hc.pow 1))).add (((num 40).mul ((hr.pow 3).mul (hc.pow 1))).neg)))).add ((((num 4076).mul ((hr.pow 2).mul (hc.pow 1))).add (((num 184).mul ((hr.pow 1).mul (hc.pow 1))).add ((num 16).mul (hr.pow 3)))).add ((((num 416).mul (hr.pow 2)).neg).add ((((num 2896).mul (hr.pow 1)).neg).add ((num 800).neg))))))
  unfold auxW2c
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem recipRedW2c (_co : ConstantsIn O)
    (hr : Reduces O r u) (hc : Reduces O c v) :
    Reduces O (recipW2c r c) (recipW2c u v) := by
  have num (n:ℕ) : Reduces O (n:F) (n:ResidueField O) :=
    ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := ((((((num 16).mul ((hr.pow 3).mul (hc.pow 6))).add (((num 416).mul ((hr.pow 2).mul (hc.pow 6))).neg)).add ((((num 2896).mul ((hr.pow 1).mul (hc.pow 6))).neg).add ((((num 800).mul (hc.pow 6)).neg).add ((num 4).mul ((hr.pow 4).mul (hc.pow 5)))))).add (((((num 40).mul ((hr.pow 3).mul (hc.pow 5))).neg).add ((num 4076).mul ((hr.pow 2).mul (hc.pow 5)))).add (((num 184).mul ((hr.pow 1).mul (hc.pow 5))).add (((num 96).mul ((hr.pow 4).mul (hc.pow 4))).add (((num 2716).mul ((hr.pow 3).mul (hc.pow 4))).neg))))).add (((((num 1020).mul ((hr.pow 2).mul (hc.pow 4))).add ((num 136).mul ((hr.pow 1).mul (hc.pow 4)))).add (((num 608).mul ((hr.pow 4).mul (hc.pow 3))).add ((((num 1390).mul ((hr.pow 3).mul (hc.pow 3))).neg).add (((num 286).mul ((hr.pow 2).mul (hc.pow 3))).neg)))).add ((((num 384).mul ((hr.pow 4).mul (hc.pow 2))).add ((((num 77).mul ((hr.pow 3).mul (hc.pow 2))).neg).add (((num 77).mul ((hr.pow 2).mul (hc.pow 2))).neg))).add (((num 64).mul ((hr.pow 4).mul (hc.pow 1))).add (((num 34).mul ((hr.pow 3).mul (hc.pow 1))).add ((num 1).mul (hr.pow 3)))))))
  unfold recipW2c
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem testRedW2c (_co : ConstantsIn O)
    (hr : Reduces O r u) (hc : Reduces O c v) :
    Reduces O (testW2c r c) (testW2c u v) := by
  have num (n:ℕ) : Reduces O (n:F) (n:ResidueField O) :=
    ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have d := (((((((num 48).mul ((hr.pow 6).mul (hc.pow 9))).add (((num 6).mul ((hr.pow 5).mul (hc.pow 9))).neg)).add (((num 4096).mul ((hr.pow 7).mul (hc.pow 8))).add (((num 2992).mul ((hr.pow 6).mul (hc.pow 8))).add (((num 126).mul ((hr.pow 5).mul (hc.pow 8))).neg)))).add ((((num 36864).mul ((hr.pow 7).mul (hc.pow 7))).add ((((num 4).mul ((hr.pow 6).mul (hc.pow 7))).neg).add (((num 14806).mul ((hr.pow 5).mul (hc.pow 7))).neg))).add ((((num 306).mul ((hr.pow 4).mul (hc.pow 7))).neg).add (((num 113664).mul ((hr.pow 7).mul (hc.pow 6))).add (((num 154744).mul ((hr.pow 6).mul (hc.pow 6))).neg))))).add ((((((num 91684).mul ((hr.pow 5).mul (hc.pow 6))).neg).add (((num 16584).mul ((hr.pow 4).mul (hc.pow 6))).add ((num 129024).mul ((hr.pow 7).mul (hc.pow 5))))).add ((((num 637148).mul ((hr.pow 6).mul (hc.pow 5))).neg).add (((num 2974).mul ((hr.pow 5).mul (hc.pow 5))).add ((num 182692).mul ((hr.pow 4).mul (hc.pow 5)))))).add (((((num 2078).mul ((hr.pow 3).mul (hc.pow 5))).neg).add (((num 28416).mul ((hr.pow 7).mul (hc.pow 4))).add (((num 776652).mul ((hr.pow 6).mul (hc.pow 4))).neg))).add (((num 974304).mul ((hr.pow 5).mul (hc.pow 4))).add (((num 527960).mul ((hr.pow 4).mul (hc.pow 4))).add (((num 67252).mul ((hr.pow 3).mul (hc.pow 4))).neg)))))).add ((((((num 2304).mul ((hr.pow 7).mul (hc.pow 3))).add (((num 82060).mul ((hr.pow 6).mul (hc.pow 3))).neg)).add (((num 1561864).mul ((hr.pow 5).mul (hc.pow 3))).add ((((num 56332).mul ((hr.pow 4).mul (hc.pow 3))).neg).add (((num 474056).mul ((hr.pow 3).mul (hc.pow 3))).neg)))).add (((((num 8936).mul ((hr.pow 2).mul (hc.pow 3))).neg).add (((num 64).mul ((hr.pow 7).mul (hc.pow 2))).add ((num 800).mul ((hr.pow 6).mul (hc.pow 2))))).add ((((num 89816).mul ((hr.pow 5).mul (hc.pow 2))).neg).add ((((num 1280096).mul ((hr.pow 4).mul (hc.pow 2))).neg).add (((num 735048).mul ((hr.pow 3).mul (hc.pow 2))).neg))))).add (((((num 103328).mul ((hr.pow 2).mul (hc.pow 2))).add (((num 216).mul ((hr.pow 6).mul (hc.pow 1))).add (((num 17224).mul ((hr.pow 5).mul (hc.pow 1))).neg))).add (((num 336312).mul ((hr.pow 4).mul (hc.pow 1))).add (((num 353928).mul ((hr.pow 3).mul (hc.pow 1))).add ((num 460720).mul ((hr.pow 2).mul (hc.pow 1)))))).add ((((num 10880).mul ((hr.pow 1).mul (hc.pow 1))).add ((((num 160).mul (hr.pow 5)).neg).add ((num 1760).mul (hr.pow 4)))).add ((((num 164640).mul (hr.pow 3)).neg).add (((num 155680).mul (hr.pow 2)).add ((num 7360).mul (hr.pow 1))))))))
  unfold testW2c
  simp only [Nat.cast_one,Nat.cast_ofNat] at d
  convert d using 1 <;> ring

private theorem coprimeW2c {L : Type} [Field L] [CharZero L] (x : L)
    (a : auxW2c 1 x=0) (b : testW2c 1 x=0) : False := by
  apply (show (3994536166515015623717194479697920:L) ≠ 0 by norm_num)
  unfold auxW2c at a
  unfold testW2c at b
  linear_combination (-94465848351897581803847778*x^8-15648669128288408108590026346*x^7-46795128535804112632109601028*x^6+334268929895788095877409544452*x^5
    +234246804539262180826271292056*x^4-1325441976629485838559512976088*x^3+1866309691709948835490884476096*x^2-2968672211369867530916467864192*x
    -975228556278079986259080683520)*a+(2249186865521370995329709*x^5+220178174024156815616230346*x^4+483240112415857722909309326*x^3-3368667171446876690487035996*x^2
    +4109482081374206328830231528*x-7023140474805357943065441536)*b


theorem specialW2c (tr : Transcendental ℂ r)
    (a : auxW2c r c=0) (b : testW2c r c=0) : False := by
  have ind : AlgebraicIndependent ℂ (fun _ : Unit => r) :=
    algebraicIndependent_unique_type_iff.mpr tr
  obtain ⟨W,lo,w⟩ := place_center ind (fun _ => 1)
  change ConstantsIn W at lo
  have hr : Reduces W r 1 := by
    rw [← map_one (putConstant lo)]
    exact lo.shift (w ())
  letI : CharZero (ResidueField W) := lo.characteristic
  have mc : c ∈ W := by
    by_contra out
    have nc : c≠0 := by intro eq;exact out (eq.symm ▸ W.zero_mem)
    let t : W := ⟨c⁻¹,(W.mem_or_inv_mem c).resolve_left out⟩
    have ti : Reduces W c⁻¹ (residue W t) := Reduces.self t
    have zi : residue W t = 0 := by
      by_contra n
      have rr := ti.inv n
      rw [inv_inv] at rr
      obtain ⟨z,ee,_⟩ := rr
      exact out (ee ▸ z.property)
    rw [zi] at ti
    have hrev : recipW2c r c⁻¹=0 := by
      unfold recipW2c
      unfold auxW2c at a
      let t := c⁻¹
      have ic : c*t-1=0 := sub_eq_zero.mpr (mul_inv_cancel₀ nc)
      linear_combination t^6*a + (-c^5*r^3*t^5-64*c^4*r^4*t^5-34*c^4*r^3*t^5-c^4*r^3*t^4
        -384*c^3*r^4*t^5-64*c^3*r^4*t^4+77*c^3*r^3*t^5-34*c^3*r^3*t^4
        -c^3*r^3*t^3+77*c^3*r^2*t^5-608*c^2*r^4*t^5-384*c^2*r^4*t^4
        -64*c^2*r^4*t^3+1390*c^2*r^3*t^5+77*c^2*r^3*t^4-34*c^2*r^3*t^3
        -c^2*r^3*t^2+286*c^2*r^2*t^5+77*c^2*r^2*t^4-96*c*r^4*t^5
        -608*c*r^4*t^4-384*c*r^4*t^3-64*c*r^4*t^2+2716*c*r^3*t^5
        +1390*c*r^3*t^4+77*c*r^3*t^3-34*c*r^3*t^2-c*r^3*t
        -1020*c*r^2*t^5+286*c*r^2*t^4+77*c*r^2*t^3-136*c*r*t^5
        -4*r^4*t^5-96*r^4*t^4-608*r^4*t^3-384*r^4*t^2
        -64*r^4*t+40*r^3*t^5+2716*r^3*t^4+1390*r^3*t^3
        +77*r^3*t^2-34*r^3*t-r^3-4076*r^2*t^5
        -1020*r^2*t^4+286*r^2*t^3+77*r^2*t^2-184*r*t^5
        -136*r*t^4)*ic
    have bad := recipRedW2c lo hr ti
    rw [hrev] at bad
    have eq := bad.unique (Reduces.zero W)
    norm_num [recipW2c] at eq
  have hc := Reduces.self (⟨c,mc⟩ : W)
  have ra := auxRedW2c lo hr hc
  have rb := testRedW2c lo hr hc
  change Reduces W (auxW2c r c) _ at ra
  change Reduces W (testW2c r c) _ at rb
  rw [a] at ra
  rw [b] at rb
  exact coprimeW2c _ (ra.unique (Reduces.zero W)) (rb.unique (Reduces.zero W))

end QSR.Integration.Ord.AxisField.Lower
