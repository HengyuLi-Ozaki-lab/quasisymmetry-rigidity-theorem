import RateW0l
import RealW0l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

noncomputable def JointPoleW0l (h : Ready u m) (O : ValuationSubring K) : Prop :=
  ConstantsIn O ∧ k h∉O ∧ W h∉O ∧ X h/k h∉O

noncomputable def LocalW0l (h : Ready u m) (O : ValuationSubring K) (q : ℚ) : Prop :=
  let η := (X h)⁻¹
  let R := (q:ResidueField O)
  ∃ g : PeakDataW0l h O η R, ∃ (C : ℂ) (z T : ResidueField O),
    C^2 = -4*(m.a:ℂ)^2 ∧ putConstant g.co C*(R+1)=z ∧ z≠0 ∧
    Reduces O (η*V76 h) z ∧ z^2= -4*(putConstant g.co (m.a:ℂ))^2*(R+1)^2 ∧
    offsetW1j h C∈intrinsic h ∧ Reduces O (η*offsetW1j h C) 0 ∧
    Reduces O (offsetW1j h C/(η*k h^2)) T ∧
    4*(R+1)*(8*R^2-2*R-4)*putConstant g.co C*T=(5*R^2+16*R+8)*(putConstant g.co (m.a:ℂ))^2 ∧
    Reduces O (η*k h^2*U h) (-z/2) ∧
    (Reduces O (U h) 0 ↔ q<2) ∧ (U h∉O ↔ 2<q)

theorem localW0l (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (bounds : BoundsW0k h) (pole : JointPoleW0l h O) :
    ∃ q : ℚ, 1<q ∧ realCoefficientW0l m r=(parameterW0l q:ℝ) ∧ LocalW0l h O q := by
  obtain ⟨co,out,ow,bad⟩ := pole
  have bx : X h∉O := by
    intro mx
    apply bad
    rw [div_eq_mul_inv]
    exact O.toSubring.mul_mem mx ((O.mem_or_inv_mem _).resolve_left out)
  obtain ⟨_,R,clock,_⟩ := (ends O co out).resolve_left (fun p => bx p.1)
  have g := dataW0l r rows clock (bounds _ co out bx).1 ow bad
  obtain ⟨q,gt,eq⟩ := ratioW0l g
  subst R
  obtain ⟨z,hz,sz⟩ := earlyW0l r rows g
  obtain ⟨C,sq,cz,mL,tiny⟩ := liftW0l g hz sz
  obtain ⟨T,ht,eq0,eq1⟩ := compareW0l r rows g g.co sq mL tiny
  letI : CharZero (ResidueField O) := g.co.characteristic
  have n : (q:ResidueField O)+1≠0 := by exact_mod_cast (show q+1≠0 by linarith)
  have na : putConstant g.co (m.a:ℂ)≠0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nz : z≠0 := by
    intro e
    rw [e,zero_pow (by decide : 2≠0)] at sz
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) (pow_ne_zero 2 n) sz.symm
  exact ⟨q,gt,actualW0l m r g.co gt eq0,g,C,z,T,sq,cz,nz,hz,sz,mL,tiny,ht,eq1,
    rateUW0l g (q:=q) rfl hz nz⟩

noncomputable def PeakW0l (h : Ready u m) (r : Remaining) : Prop :=
  (∃ O, JointPoleW0l h O) → ∃! q : ℚ, 1<q ∧ realCoefficientW0l m r=(parameterW0l q:ℝ) ∧
    -(161/2:ℚ)<parameterW0l q ∧ parameterW0l q< -(5/8:ℚ) ∧
    ∀ O, JointPoleW0l h O → LocalW0l h O q

theorem peakW0l (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (bounds : BoundsW0k h) : PeakW0l h r := by
  rintro ⟨O,pole⟩
  obtain ⟨q,gt,eq,_⟩ := localW0l r rows ends bounds pole
  have uniq (s : ℚ) (gs : 1<s) (es : realCoefficientW0l m r=(parameterW0l s:ℝ)) : s=q :=
    injectiveW0l gs gt (by exact_mod_cast es.symm.trans eq)
  obtain ⟨lo,hi⟩ := rangeW0l gt
  refine ⟨q,⟨gt,eq,lo,hi,?_⟩,fun s p => uniq s p.1 p.2.1⟩
  intro O' op
  obtain ⟨s,gs,es,p⟩ := localW0l r rows ends bounds op
  rwa [uniq s gs es] at p

end QSR.Integration.Ord.AxisField.Lower
