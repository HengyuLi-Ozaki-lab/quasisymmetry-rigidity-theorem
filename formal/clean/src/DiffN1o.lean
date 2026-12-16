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

variable [Algebra ℂ F] {M : IntermediateField ℂ F} {D : Derivation ℂ F F}
  {O : ValuationSubring F} [CharZero (ResidueField O)] {c u w x y a b : ResidueField O}

theorem gradN1o (reg : ∀ z ∈ M, D z / z ∈ O)
    (hc : DiffPair68 M D O c a) (hu : DiffPair68 M D O u b)
    (e : quinticN1o c u=0) :
    (231680*c^4 + 4833280*c^3*u + 323840*c^3 + 41696256*c^2*u^2 - 10278144*c^2*u + 1134000*c^2 + 253419520*c*u^3 - 162542080*c*u^2 + 6137088*c*u + 2382968*c + 881049600*u^4 - 185507840*u^3 + 119883968*u^2 + 14175280*u + 1154342)*a+(1208320*c^4 + 27797504*c^3*u - 3426048*c^3 + 380129280*c^2*u^2 - 162542080*c^2*u + 3068544*c^2 + 3524198400*c*u^3 - 556523520*c*u^2 + 239767936*c*u + 14175280*c + 12943360000*u^4 + 14410137600*u^3 + 4469748480*u^2 + 230495776*u - 2360232)*b=0 := by
  have num := DiffPair68.num M D O
  have t := (((((((num 46336).mul ((((hc.mul hc).mul hc).mul hc).mul hc)).add (((num 1208320).mul (((hc.mul hc).mul hc).mul hc)).mul hu)).add (((num 80960).mul (((hc.mul hc).mul hc).mul hc)).add (((num 13898752).mul ((hc.mul hc).mul hc)).mul (hu.mul hu)))).add ((((((num 3426048).mul ((hc.mul hc).mul hc)).mul hu).neg).add ((num 378000).mul ((hc.mul hc).mul hc))).add ((((num 126709760).mul (hc.mul hc)).mul ((hu.mul hu).mul hu)).add ((((num 81271040).mul (hc.mul hc)).mul (hu.mul hu)).neg)))).add ((((((num 3068544).mul (hc.mul hc)).mul hu).add ((num 1191484).mul (hc.mul hc))).add ((((num 881049600).mul hc).mul (((hu.mul hu).mul hu).mul hu)).add ((((num 185507840).mul hc).mul ((hu.mul hu).mul hu)).neg))).add (((((num 119883968).mul hc).mul (hu.mul hu)).add (((num 14175280).mul hc).mul hu)).add (((num 1154342).mul hc).add ((num 2588672000).mul ((((hu.mul hu).mul hu).mul hu).mul hu)))))).add (((((num 3602534400).mul (((hu.mul hu).mul hu).mul hu)).add ((num 1489916160).mul ((hu.mul hu).mul hu))).add (((num 115247888).mul (hu.mul hu)).add (((num 2360232).mul hu).neg))).add (num 398223)))
  have q := t.vanish reg
  simp only [Nat.cast_one,Nat.cast_ofNat] at q
  unfold quinticN1o at e
  convert q (by convert e using 1;ring) using 1
  ring

theorem tangentN1o (reg : ∀ z ∈ M, D z / z ∈ O) (nw : w≠0)
    (hc : DiffPair68 M D O c (w*(2*c*(1+c+2*u))))
    (hu : DiffPair68 M D O u (w*(u*(y-2*x+2*(1+c+2*u)))))
    (e : quinticN1o c u=0)
    (hy : 13*y=c+10*u+5) (hx : 26*(4*c + 80*u + 7)*x=60*c^2 + 824*c*u + 171*c + 2240*u^2 + 1286*u + 252) :
    driftN1o c u=0 := by
  have t := gradN1o reg hc hu e
  apply mul_left_cancel₀ nw
  unfold driftN1o
  linear_combination 26*(4*c + 80*u + 7)*t +
    (2*w*u*(1208320*c^4 + 27797504*c^3*u - 3426048*c^3 + 380129280*c^2*u^2 - 162542080*c^2*u + 3068544*c^2 + 3524198400*c*u^3 - 556523520*c*u^2 + 239767936*c*u + 14175280*c + 12943360000*u^4 + 14410137600*u^3 + 4469748480*u^2 + 230495776*u - 2360232))*hx - (2*w*u*(4*c + 80*u + 7)*(1208320*c^4 + 27797504*c^3*u - 3426048*c^3 + 380129280*c^2*u^2 - 162542080*c^2*u + 3068544*c^2 + 3524198400*c*u^3 - 556523520*c*u^2 + 239767936*c*u + 14175280*c + 12943360000*u^4 + 14410137600*u^3 + 4469748480*u^2 + 230495776*u - 2360232))*hy

theorem invDiffN1o (pw : DiffPair68 M D O w a) (nw : w≠0) :
    DiffPair68 M D O w⁻¹ (-(w⁻¹)^2*a) := by
  obtain ⟨p,m,r,t⟩ := pw
  refine ⟨p⁻¹,inv_mem m,r.inv nw,?_⟩
  rw [Derivation.leibniz_inv,smul_eq_mul]
  convert ((r.inv nw).pow 2).neg.mul t using 1
  <;> ring

theorem transportN1o (reg : ∀ z ∈ M, D z / z ∈ O) (nw : w≠0)
    (pc : DiffPair68 M D O c 0) (pw : DiffPair68 M D O w (-c-2*u-w^2))
    (pu : DiffPair68 M D O u (u*(y-2*x))) :
    let C := c*(w⁻¹)^2
    let U := u*(w⁻¹)^2
    13*(y*w⁻¹)=C+10*U+5 →
    26*(4*C+80*U+7)*(x*w⁻¹)=60*C^2+824*C*U+171*C+2240*U^2+1286*U+252 →
    quinticN1o C U=0 → driftN1o C U=0 := by
  intro C U hy hx e
  have h := (invDiffN1o pw nw).square
  refine tangentN1o reg nw ?_ ?_ e hy hx
  · convert pc.mul h using 1
    dsimp only [C,U]
    field_simp
    <;> ring
  · convert pu.mul h using 1
    dsimp only [C,U]
    field_simp
    <;> ring

end QSR.Integration.Ord.AxisField.Lower
