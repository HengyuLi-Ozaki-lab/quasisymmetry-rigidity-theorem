import Final2p
import Endpoint2o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

noncomputable def Star2p (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (s : ℂ) (η : K) (p t w d : ResidueField O) : Prop :=
  let f := putConstant co
  let a := f (m.a:ℂ)
  let b := f (m.b:ℂ)
  let l := f (m.lam:ℂ)
  let j := a*(3*l-f (r.K₀:ℂ))/f s
  let L := profile2m a b l w (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
  let A := f s/t^2
  let R := profileB2m a b l w (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)/t
  let Z := fixedZ2n a l d j w (f s)

  let P := η^2*δ (X h)
  let T := η*(k h)^2
  let Y := η^4 * readW0q h r PackT.rhs2o
  let O₁ := η⁻¹*η⁻¹*first2o h r s η
  let S₁ := η⁻¹*η⁻¹*second2o h r s η
  Reduces O (2*(P+2)^2*Y + 8*(P+2)*T*(5*P*O₁+S₁))
    (t*gamma2o p A t w d j (a*b) L R Z)

noncomputable def Conflict2p (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (s : ℂ) (p t w : ResidueField O) : Prop :=
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*(η*k h^2)*(z2g h s)⁻¹-4*(P+2)
  let A := putConstant co s/t^2
  let C := t*p/(p+2)^2
  ∃ d : ResidueField O, Reduces O (η⁻¹*(β-4*y)) (t+4*A*(p^2-4)-10*w+d*(p+2)) ∧
    Pair74 h O η 1 d 0 ∧ Pair74 h O η 1 C 0 ∧ Block2n m r O co s p t w d ∧ Test2o h r O co s η p t w d ∧
    ¬ Star2p h r O co s η p t w d

theorem conflict2p (r : Remaining) {O : ValuationSubring K} {co : ConstantsIn O}
    {v t p c q e w : ResidueField O} {s : ℂ} (f : FaceW2 h O co v t p c q e)
    (hy : Reduces O ((X h)⁻¹ ^ 4 * readW0q h r PackT.rhs2o) 0)
    (np : p ≠ -2) (a : Measured2o h r O co s p t w) :
    Conflict2p h r O co s p t w := by
  obtain ⟨d,hd,dd,dc,b,tst⟩ := a
  refine ⟨d,hd,dd,dc,b,tst,?_⟩
  intro star
  apply b.2.2.2
  exact gamma_residue2o co (fun h0 => np (eq_neg_of_add_eq_zero_left h0)) f.nt
    f.curvature f.speed hy tst.1 tst.2 star

noncomputable def Obstructed2p (r : Remaining) : Prop :=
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
         Integrated2k h O co s p t w ∧ Response2l h r O co s p t w ∧ (p=0 → Stationary2m h r O co s t w) ∧ Obstruction2n h r O co s p t w ∧ Conflict2p h r O co s p t w)))



theorem obstructed2p (r : Remaining) (input : Screen2p h r) :
    Obstructed2p h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,resp⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,?_⟩
  intro null
  obtain ⟨cp,s,n,b,M,d,po,pa,bn,cases⟩ := resp null
  refine ⟨cp,s,n,b,M,d,po,pa,bn,?_⟩
  rcases cases with ok | ⟨e2,hn,hq,old,sharp,integral,force,station,blocked,test⟩
  · exact .inl ok
  exact .inr ⟨e2,hn,hq,old,sharp,integral,force,station,blocked,
    conflict2p h r f.1.1 hz e2 test⟩

end QSR.Integration.Ord.AxisField.Lower

namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_obstructed2p (w : Witness80 2) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 2 ∧ Obstructed2p h r := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,s⟩ := witness_screen2p w
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,obstructed2p h r s⟩

end QSR.Integration
