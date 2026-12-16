import Obstruction2t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

noncomputable def ScaledUnit2t (O : ValuationSubring K) : Prop :=
  let T := (X h)⁻¹*k h^2
  let v := 128*(T^5*(realInclusion m.a)^3)
  v ≠ 0 ∧ v ∈ O ∧ v⁻¹ ∈ O

theorem scale_unit2t {O : ValuationSubring K} {co : ConstantsIn O} {s : ℂ}
    {v t p c q e : ResidueField O} (face : FaceW2 h O co v t p c q e)
    (integ : Integral2q h O s) : ScaledUnit2t h O := by
  obtain ⟨_,_,_,_,_,_,_,_,_,it,nt,_⟩ := integ
  obtain ⟨nz,mi⟩ := unit2t (m:=m) co m.a_ne nt it
  have n : (128:K) ∈ O := by simpa only [map_ofNat] using co (128:ℂ)
  have a : realInclusion m.a ∈ O := co _
  exact ⟨nz,O.toSubring.mul_mem n
    (O.toSubring.mul_mem (O.toSubring.pow_mem (as_member face.speed) 5) (O.toSubring.pow_mem a 3)),mi⟩

noncomputable def Obstructed2t (r : Remaining) : Prop :=
  ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v t p c q e Q E : ResidueField O),
    Tangent69 h O (X h)⁻¹ ∧ Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧
    Reduces O (U h) v ∧
    Reduces O ((X h)⁻¹ ^ 4 * readW0q h r PackT.rhs2o) 0 ∧
    (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
     AlgebraicIndependent ℂ ![w,v]) ∧ BaseW2b h O co v t p c q e Q E ∧
    (c≠p →
      letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      let a := putConstant co (m.a:ℂ)
      let r := (t*v)^2/a^2
      Transcendental ℂ r ∧ r≠0 ∧ 1+r≠0 ∧
      Pair74 h O (X h)⁻¹ 1 r (2*r*(c-p)) ∧
      r*e=ecW2d r p c q ∧ (1+r)*Q=qcW2d r p c q ∧
      row0W2d r p c q=0 ∧ row1W2d r p c q=0 ∧ row2W2d r p c q=0 ∧ row3W2d r p c q=0 ∧
      p+r*c=0 ∧ r*(c^2+4*c+2)=2 ∧ e= -c*(c+2) ∧ q=r*c*(2-c-2*r*c)) ∧
    ((putConstant co (m.a:ℂ))^2+(t*v)^2=0 →
      c=p ∧ ∃ s n b M, Null2g h O co s v t p q Q n b M ∧
        ((z2g h s ∉ O ↔ b=0) ∧ (b=0 → p= -2 ∧ q=0 ∧ n=0 ∧ M=0)) ∧
        Pair74 h O (X h)⁻¹ 1 (b-4*n) ((2-n-p)*(b-4*n)) ∧
        b=4*n ∧ ((p= -2 ∧ q=0) ∨ (p≠ -2 ∧ n=p+2 ∧ q= -p*(p+2) ∧ Start2k h r O co s p t w ∧ Sharp2k h r O co s p t w ∧
         Integrated2k h O co s p t w ∧ Response2l h r O co s p t w ∧ (p=0 → Stationary2m h r O co s t w) ∧ Obstruction2n h r O co s p t w ∧ Conflict2p h r O co s p t w ∧ ¬Cut2q h r O s ∧ Integral2q h O s ∧ Chart2q h s ∧ ¬ Laurent2r h r O s ∧
         ScaledUnit2t h O ∧ ¬ Certificate2t h r O s)))



theorem obstructed2t (r : Remaining) (rows : FieldRows h r) (input : Obstructed2r h r) :
    Obstructed2t h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,resp⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,?_⟩
  intro null
  obtain ⟨cp,s,n,b,M,d,po,pa,bn,cases⟩ := resp null
  refine ⟨cp,s,n,b,M,d,po,pa,bn,?_⟩
  rcases cases with ok | ⟨e2,hn,hq,old,sharp,integral,force,station,blocked,test,bad,chart,jets,contra⟩
  · exact .inl ok
  exact .inr ⟨e2,hn,hq,old,sharp,integral,force,station,blocked,test,bad,chart,jets,
    contra,scale_unit2t h f.1.1 chart,obstruction2t r rows co g chart contra⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_obstructed2t (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Obstructed2t h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_obstructed2r w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,obstructed2t h r rows s⟩

end QSR.Integration

