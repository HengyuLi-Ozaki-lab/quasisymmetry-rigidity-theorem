import RankAC
import TieAC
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
namespace SmallAC
open FaceZ



theorem makeD (h : Ready u m) (co : ConstantsIn O) (g : TangentT1 h O) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    ∃ (L : IntermediateField ℂ (ResidueField O)) (D : Derivation ℂ L L),
      (∀ x, x ∈ L ↔ ∃ z ∈ intrinsic h, Reduces O z x) ∧
      (∀ x : L, Pair74 h O 1 1 (x:ResidueField O) (D x:ResidueField O)) := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have regular (z : K) (hz : z∈intrinsic h) (v : z∈O) : (1:K)*δ z∈O := by
    rw [one_mul]
    exact (g.2.2.2 _ hz 1).1 v
  let L := residueField79 h co
  have lifts : ∀ x : L, ∃ y : L, Pair74 h O 1 1 x y := by
    intro x
    obtain ⟨z,hz,p⟩ : ∃ z ∈ intrinsic h, Reduces O z x := x.property
    let t : O := ⟨_, regular z hz (Fast.as_member p)⟩
    have y : Reduces O (1*δ z) (residue O t) := Reduces.self t
    have mem : residue O t ∈ L :=
      ⟨_,mul_mem (one_mem _) (intrinsic_stable h _ hz),y⟩
    exact ⟨⟨_,mem⟩,z,hz,by rw [one_mul];exact p,by rw [one_mul];exact y⟩
  choose d hd using lifts
  have eq (x y : L) (q : Pair74 h O 1 1 x y) : d x = y :=
    Subtype.ext (Pair74.uniqueLogW1e g.2.2.1 (hd x) q)
  let D : Derivation ℂ L L := {
    toFun := d
    map_add' := fun x y => eq _ _ ((hd x).add (hd y))
    map_smul' := by
      intro c x
      apply eq
      have q := (Pair74.cst (h:=h) (η:=1) co c).times (hd x)
      rw [mul_zero,add_zero] at q
      exact q
    map_one_eq_zero' := by
      apply eq
      have q := Pair74.cst (h:=h) (η:=1) co 1
      rw [map_one] at q
      exact q
    leibniz' := fun x y => eq _ _ ((hd x).times (hd y)) }
  exact ⟨L,D,fun _ => Iff.rfl,hd⟩


theorem arrange (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (sel : Selected80 h 1) (fin : CurvatureTwo h)
    (prev : EndsW1o h) (base : ∀ z ∈ FW1g h, z∈O) (st : Reduces O (k h)⁻¹ 0)
    (g : TangentT1 h O) (sm : Reduces O (torque h/k h) 0) (mt : torque h∉O)
    (co : ConstantsIn O) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    ∃ (L : IntermediateField ℂ (ResidueField O)) (D : Derivation ℂ L L)
      (w y q : L) (n j : ℕ) (C H : ℂ),
      Transcendental ℂ w ∧ (∀ P : IntermediateField ℂ L, w∈P → ∀ x : L, IsAlgebraic P x) ∧
      q≠0 ∧ n≠0 ∧ C≠0 ∧ 3*H-2=0 ∧ D w= -algebraMap ℂ L C-w^2 ∧
      D y=gradY (algebraMap ℂ L C) (algebraMap ℂ L H) w y ∧
      D q=q*((n:L)*y-(j:L)*(algebraMap ℂ L H*w)) := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨L,D,mem,pair⟩ := makeD h co g
  have lift {x d : ResidueField O} {z : K} (m : z∈intrinsic h)
      (a : Reduces O z x) (b : Reduces O (δ z) d) :
      ∃ v : L, (v:ResidueField O)=x ∧ (D v:ResidueField O)=d := by
    have mx : x ∈ L := (mem x).mpr ⟨z,m,a⟩
    exact ⟨⟨x,mx⟩,rfl,Pair74.uniqueLogW1e g.2.2.1 (pair ⟨x,mx⟩)
      ⟨z,m,by rwa [one_mul],by rwa [one_mul,one_mul]⟩⟩
  obtain ⟨w,y,wt,rw,dw,rx,ry,dy,eh⟩ := prepare r rows tw prev base st g sm mt co
  obtain ⟨n,j,q,nn,nq,rq⟩ := tie fin base st mt
  have nt : torque h≠0 := by intro eq;rw [eq] at mt;exact mt O.zero_mem
  have dq := rq.mul (((num O n).mul ry).sub ((num O j).mul rx))
  rw [←derivative_ratio nt] at dq
  have l : QSR.Integration.Ord.AxisField.L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mY : speed h∈intrinsic h := div_mem (intrinsic_stable h _ (torsion_mem h)) (torsion_mem h)
  have mR : ratio h n j∈intrinsic h := div_mem (pow_mem (torsion_mem h) n)
    (pow_mem (intrinsic_jets h 0).1 j)
  obtain ⟨a,rfl,da⟩ := lift (l (first_coords h).2.1) rw dw
  obtain ⟨b,rfl,db⟩ := lift mY ry dy
  obtain ⟨v,rfl,dv⟩ := lift mR rq dq
  have ta : Transcendental ℂ a := by
    intro alg
    exact wt ((isAlgebraic_algHom_iff L.val L.val.injective).mpr alg)
  refine ⟨L,D,a,b,v,n,j,SmallAB.cst m,SmallAB.slope m r,ta,baseRank sel co st L mem a ta,
    fun e => nq (by rw [e];rfl),nn,?_,?_,Subtype.ext da,?_,?_⟩
  · unfold SmallAB.cst
    rw [←Complex.ofReal_mul]
    exact Complex.ofReal_ne_zero.mpr m.laws.elliptic.ne'
  · apply (putConstant co).injective
    rwa [map_sub,map_mul,map_ofNat,map_ofNat,map_zero]
  · apply L.val.injective
    simp only [gradY,map_sub,map_mul,map_pow,map_ofNat,AlgHom.commutes]
    exact db
  · apply L.val.injective
    simp only [map_sub,map_mul,map_natCast,AlgHom.commutes]
    exact dv

end SmallAC
end QSR.Integration.Ord.AxisField.Lower
