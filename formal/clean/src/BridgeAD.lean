import ConstantAD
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
namespace EqualAD
open FaceZ




variable {F : Type} [Field F] [Algebra ℂ F] {V : ValuationSubring F}
    {L : IntermediateField ℂ F} {D : Derivation ℂ F F} {μ t : F}


open SmallAC

theorem descend (sel : Selected80 h 1) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : TangentT1 h O)
    {w x y d f t : ResidueField O}
    (tr : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      Transcendental ℂ w)
    (rw : Reduces O (W h) w)
    (dw : Reduces O (δ (W h)) (-FaceZ.constant h co-w^2))
    (rx : Reduces O (X h) x) (dx : Reduces O (δ (X h)) d)
    (ry : Reduces O (speed h) y) (dy : Reduces O (δ (speed h)) f)
    (rt : Reduces O (torque h/k h) t) (nt : t≠0)
    {l p q r k0 k1 k2 k3 k4 k5 k6 : ℂ}
    (init : Leading (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co l) (putConstant co p) (putConstant co q) (putConstant co r) (putConstant co k0) (putConstant co k1) (putConstant co k2) (putConstant co k3) (putConstant co k4) (putConstant co k5) (putConstant co k6) w x y t d f) :
    y=x ∧ f=d ∧ ∃ Z : ℂ, Z≠0 ∧ putConstant co Z*t^2=1 := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨L,D,mem,pair⟩ := makeD h co g
  have lift {x d : ResidueField O} {z : K} (m : z∈intrinsic h)
      (a : Reduces O z x) (b : Reduces O (δ z) d) :
      ∃ v : L, (v:ResidueField O)=x ∧ (D v:ResidueField O)=d := by
    have mx : x ∈ L := (mem x).mpr ⟨z,m,a⟩
    exact ⟨⟨x,mx⟩,rfl,Pair74.uniqueLogW1e g.2.2.1 (pair ⟨x,mx⟩)
      ⟨z,m,by rwa [one_mul],by rwa [one_mul,one_mul]⟩⟩

  have lt : QSR.Integration.Ord.AxisField.L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mY : speed h∈intrinsic h := div_mem (intrinsic_stable h _ (torsion_mem h)) (torsion_mem h)
  have mT : torque h/k h ∈ intrinsic h := div_mem (torsion_mem h) (intrinsic_jets h 0).1
  have nz := (div_ne_zero_iff.mp (rt.nonzero nt)).1
  have dt : Reduces O (δ (torque h/k h)) (t*(y-x)) := by
    have eq := derivative_ratio nz 1 1
    simp only [ratio,Nat.cast_one,pow_one,one_mul] at eq
    rw [eq]
    exact rt.mul (ry.sub rx)
  obtain ⟨W,rfl,eW⟩ := lift (lt (first_coords h).2.1) rw dw
  obtain ⟨X,rfl,eX⟩ := lift (lt (first_coords h).2.2.2) rx dx
  obtain ⟨Y,rfl,eY⟩ := lift mY ry dy
  obtain ⟨T,rfl,eT⟩ := lift mT rt dt
  subst d
  subst f
  have ta : Transcendental ℂ W := by
    intro alg
    exact tr ((isAlgebraic_algHom_iff L.val L.val.injective).mpr alg)
  have one : RankOne D W := ⟨ta,baseRank sel co st L mem W ta⟩
  have na := Complex.ofReal_ne_zero.mpr m.a_ne
  have nb : (m.b:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have nT : T≠0 := fun e => nt (by rw [e];rfl)
  have i : Leading (algebraMap ℂ L (m.a:ℂ)) (algebraMap ℂ L (m.b:ℂ)) (algebraMap ℂ L l) (algebraMap ℂ L p) (algebraMap ℂ L q) (algebraMap ℂ L r) (algebraMap ℂ L k0) (algebraMap ℂ L k1) (algebraMap ℂ L k2) (algebraMap ℂ L k3) (algebraMap ℂ L k4) (algebraMap ℂ L k5) (algebraMap ℂ L k6) W X Y T (D X) (D Y) := by
    obtain ⟨a,b,c⟩ := init
    refine ⟨?_,?_,?_⟩
    all_goals
      apply L.val.injective
      simp only [FaceZ.radial,Equal0v.corrR,Equal0v.corrH,Equal0v.corrJ,SmallAB.residual,
        map_add,map_mul,map_sub,map_neg,map_pow,map_zero,map_ofNat,AlgHom.commutes]
    · exact a
    · exact b
    · exact c
  have e0 : D W= -algebraMap ℂ L ((m.a:ℂ)*(m.b:ℂ))-W^2 := Subtype.ext eW
  have e1 : D T=T*(Y-X) := Subtype.ext eT
  obtain ⟨e,Z,nZ,p⟩ := rigid na nb nT one e0 e1 i
  subst Y
  exact ⟨rfl,rfl,Z,nZ,congrArg L.val p⟩

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
