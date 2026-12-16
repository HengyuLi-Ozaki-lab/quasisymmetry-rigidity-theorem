import JetTB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTB
open FaceZ




variable {η γ ρ : K} {R D Y Q : ResidueField O} {i : ℂ}

theorem logScale (g : ClockW0j h O η R) :
    Reduces O (η*δ (η*k h^2)/(η*k h^2)) (2-R) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ne := g.ne
  have a : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  convert (a.add a).add g.de using 1
  · rw [sq,Derivation.leibniz,Derivation.leibniz]
    simp only [smul_eq_mul,X]
    field_simp;ring
  ring

theorem large (g : ClockW0j h O η R) (hi : i^2= -1)
    (rw : Reduces O (η*W h) (-R)) (sk : Reduces O (η*k h) 0)
    (sv : Reduces O (η*shift h i) 0) (pole : shift h i/(η*k h^2)∉O) :
    ∃ D : ResidueField O, PosIW1i (D+R-2) ∧ PosIW1i (R-D) ∧
      Hyp h O η R i (shift h i)⁻¹ (η*shift h i) D 1 0 := by
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have mL := (shiftMem h i).2.1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ns := mul_ne_zero g.ne (pow_ne_zero 2 nk)
  have nL : shift h i≠0 := by intro h0;rw [h0,zero_div] at pole;exact pole O.zero_mem
  obtain ⟨v,t,_,red⟩ := pole_inverse pole
  have vt := eq_inv_of_mul_eq_one_left t
  rw [inv_div] at vt
  have small : Reduces O ((η*k h^2)/shift h i) 0 := ⟨v,vt,red⟩
  obtain ⟨D,dy⟩ := EqualAD.datum _ (g.log _ mL)
  have ne := g.ne
  have d : Reduces O (η*δ ((η*k h^2)/shift h i)/((η*k h^2)/shift h i)) ((2-R)-D) := by
    convert (logScale g).sub dy using 1
    rw [div_eq_mul_inv (η*k h^2) (shift h i),Derivation.leibniz,Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    field_simp;ring
  have py := g.strict _ (div_mem (mul_mem g.me (pow_mem mk 2)) mL)
    (div_ne_zero ns nL) small _ d
  rw [show -((2-R)-D)=D+R-2 by ring] at py
  have up := g.strict _ (mul_mem mL g.me) (mul_ne_zero nL ne)
    (by rw [mul_comm];exact sv) _ (CommonTA.logStep g nL (show Reduces O
      (η*δ (shift h i)/shift h i) (- -D) by rw [neg_neg];exact dy))
  rw [show - -(-D+R)=R-D by ring] at up
  have q : Reduces O ((η*k h)^2/(η*shift h i)) 0 := by
    convert small using 1
    field_simp <;> ring
  refine ⟨D,py,up,g,hi,rw,⟨mul_ne_zero ne nL,sk,sv,as_member q⟩,
    ?_,inv_mem mL,logInvW1jS nL dy,?_,q⟩
  · field_simp
  rw [inv_mul_cancel₀ nL];exact Reduces.one O

theorem finite (g : ClockW0j h O η R) (hi : i^2= -1)
    (rw : Reduces O (η*W h) (-R)) (sk : Reduces O (η*k h) 0)
    (rv : Reduces O (shift h i/(η*k h^2)) Y) :
    Hyp h O η R i (η*k h^2)⁻¹ ((η*k h)^2) (2-R) Y 1 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ne := g.ne
  have n := pow_ne_zero 2 (mul_ne_zero ne nk)
  have q : Reduces O ((η*k h)^2/(η*k h)^2) 1 := by
    rw [div_self n];exact Reduces.one O
  rw [div_eq_inv_mul] at rv
  refine ⟨g,hi,rw,⟨n,sk,?_,as_member q⟩,?_,
    inv_mem (mul_mem g.me (pow_mem (intrinsic_jets h 0).1 2)),
    logInvW1jS (mul_ne_zero ne (pow_ne_zero 2 nk)) (logScale g),rv,q⟩
  · simpa only [zero_pow (by decide : 2≠0)] using sk.pow 2
  field_simp <;> ring

end CommonTB
end QSR.Integration.Ord.AxisField.Lower
