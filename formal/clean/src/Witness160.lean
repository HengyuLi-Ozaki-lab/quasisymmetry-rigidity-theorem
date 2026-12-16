import MismatchI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 150000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m)

noncomputable def Response160 (r : Remaining) : Prop :=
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
        b=4*n ∧ p= -2 ∧ q=0 ∧ M=(2-n)*n ∧ n+1≠0 ∧
        (n≠0 → ScaleI.Bounds h O s ∧ ScaleI.Ratios h O s n ∧
          (n=2 → Reduces O (First2z.forcing h s) (2048*putConstant co (-s/4)/t^3-16) ∧
            ¬ First2z.Last h O co s w t) ∧
          (ChangeI.ObservationsN h O co s n w t →
            n=2 ∧ Reduces O (First2x.shift h s/First2x.amp h s)
              (1024*putConstant co (-s/4)/t^3+16-64*w/t) ∧ ¬ ChangeI.ThirdN h O co s w t)))

theorem narrow160 (r : Remaining) (input : Response160 h r) : Narrow2v h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,resp⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,?_⟩
  intro null
  obtain ⟨cp,s,n,b,M,d,po,pa,bn,hp,hq,_⟩ := resp null
  exact ⟨cp,s,n,b,M,d,po,pa,bn,hp,hq⟩

theorem response160 (r : Remaining) (rows : FieldRows h r) (input : Narrow2v h r) :
    Response160 h r := by
  obtain ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,resp⟩ := input
  refine ⟨O,co,w,v,t,p,c,q,e,Q,E,g,st,hw,hu,hz,ind,f,obs,?_⟩
  intro null
  obtain ⟨cp,s,n,b,M,d,po,pa,bn,hp,hq⟩ := resp null
  obtain ⟨_,flow,np⟩ := First2x.in_family g d hp hq
  refine ⟨cp,s,n,b,M,d,po,pa,bn,hp,hq,flow,np,?_⟩
  intro hn
  have nw : w≠0 := by
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    have tw : Transcendental ℂ w := ind.transcendental 0
    intro eq
    rw [eq] at tw
    exact tw isAlgebraic_zero
  letI : CharZero (ResidueField O) := co.characteristic
  have fc := f.1.1
  obtain ⟨_,_,sd,_⟩ := First2x.coordinates r st g hw hu fc f.2.1 d po.1 hp hq hn
  have bounds := ScaleI.physical r rows st g hw hu fc f.2.1 d po.1 hp hq hn
  refine ⟨bounds, ScaleI.ratios co hn d.rate sd bounds, ?_,
    ChangeI.corrected r rows st g hw hu fc f.2.1 d po.1 hp hq hn nw⟩
  intro two
  have ns : putConstant co s ≠ 0 := by
    rw [d.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero fc.nt fc.nv)
  have actual := Force2aa.actual r rows st g hw hu fc f.2.1 d po.1 hp hq two
  exact ⟨actual, ScaleI.mismatch fc.nt ns actual⟩

end QSR.Integration.Ord.AxisField.Lower
