import SliceW4m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 25000000
set_option maxRecDepth 197000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} {η : K}

theorem physicalW4m {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}
    (rank : Algebra.trdeg ℂ (intrinsic h) = 3)
    (fin : FiniteOver (intrinsic h) (Coefficients h))
    (hu : Reduces O (U h) v) (vert : Vertical71 h O η)
    (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v])
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (pZ : Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃)
    (pJ : Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃)
    (v1 : z₂/d^2=1) (t0 : u₁/d=0) (g1 : putConstant co (m.a:ℂ)*γ/(2*d)= -1)
    (tan : Tangent69 h O η) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
      (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
    Edges139 O (extend133 h r σ) ∧ Limits140 O (extend133 h r σ) ∧
      Marks141 O (extend133 h r σ) ∧ Corrected141 O (extend133 h r σ) ∧
       GraphW4a O (extend133 h r σ) ∧ UnitsW4a O (extend133 h r σ) ∧
       ScalarW4b O (extend133 h r σ) ρ ∧
       Transport4c.Mixed O (intrinsic h) ρ E A (1/(A*Z)) (W h) ∧
       Transport4c.Rigid O E A (1/(A*Z)) (W h) ∧
       Drift4d.System O (intrinsic h) ρ (extend133 h r σ) ∧
       Drift4d.Expansion O (extend133 h r σ) ρ i m.a m.b m.lam r.K₀
         (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) ∧
       Drift4d.ExactSize O (intrinsic h) ρ A E (Drift4d.diffE (extend133 h r σ) ρ) ∧
       Drift4d.RankOne O (intrinsic h) A ∧ Drift4d.Cutoff O (intrinsic h) ρ ∧
       Drift4d.Ratio O (intrinsic h) ρ A E (1/(A*Z)) ∧
       Drift4d.Fixed O (intrinsic h) ρ co w ∧
       Face4h.Result O (extend133 h r σ) i m.a m.b m.lam r.K₀ (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) ∧
       Spectrum4j.TestResult O (intrinsic h) ρ (extend133 h r σ) m.a m.b m.lam r.K₀
         (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) ∧
       Spectrum4j.Table O (intrinsic h) ρ (extend133 h r σ) (Spectrum4j.chartRing (extend133 h r σ)) ∧
       Face4m.Slice O (intrinsic h) ρ (extend133 h r σ) m.a m.b m.lam r.K₀
         (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) := by
  intro a A Z J ρ E T V U F L G σ
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨mem,ng,rg,rx,rz,rv,ru,_,_⟩ := actual139 h r st hw chart pt drive pZ pJ v1 t0 g1 tan
  have ne : E ≠ 0 := drive.2.2.1
  obtain ⟨sq,hiv,_,nx,nd,_,_,_,_,_,nz,_,hZ,_⟩ := id chart
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have ri : (algebraMap ℂ K i)^2 = -1 := by
    rw [← map_pow,sq,map_neg,map_one]
  have nz₀ : E/G^2 ≠ 0 := div_ne_zero ne (pow_ne_zero _ ng)
  let ξ := extend133 h r σ
  have c : Base139 O ξ :=
    ⟨⟨extend_mem133 h r co σ mem,ri,nA,nz₀,rz,rA⟩,rg,rx,rv,ru⟩
  obtain ⟨ed,lim,marks,cor,graph,units,scalar,mixed,rigid,sys,ex,late,one,cut,ratio,fixed,res,test,tab⟩ :=
    physicalW4k h r rank fin hu vert rows st hw ind chart pt drive pZ pJ v1 t0 g1 tan
  have mi := extended138 h r (σ:=σ) (memory131 h r chart).1
  have fr : Spectrum4j.FixedSlots ξ :=
    Spectrum4j.chartConstants h r i G A (1/(A*Z)) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
  refine ⟨ed,lim,marks,cor,graph,units,scalar,mixed,rigid,sys,ex,late,one,cut,ratio,fixed,res,test,
    tab,?_⟩
  have law := drive138 h r (σ:=σ) (actual_drive131 h r chart)
  exact Face4m.sliced (σ:=ξ) co c sys fr mi lim law cut ex hw (by
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    exact ind.transcendental 0) rfl rfl rfl rfl rfl rfl rfl rfl m.laws.elliptic sq

end QSR.Integration.Ord.AxisField.Lower

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

noncomputable def SurvivingW4m : Prop :=
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K)
      (i : ℂ) (b d u₁ z₂ u₂ γ z₃ u₃ : ResidueField O),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 4 ∧
      Size94 h r O η ∧ Chart95 h r O co v η i b d ∧ Points96 h O η i u₁ z₂ u₂ γ ∧
      Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃ ∧
      Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃ ∧
      System98 (putConstant co (m.a:ℂ)) d u₁ z₂ u₂ γ z₃ u₃ ∧
      Choices99 h O η (putConstant co (m.a:ℂ)) d u₁ z₂ γ ∧ Drive100 h r O η i b d u₁ ∧
      Drifts101 h O i d u₁ z₂ u₂ ∧ InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ ∧
      InChart103 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ ∧
      z₂/d^2=1 ∧ u₁/d=0 ∧ putConstant co (m.a:ℂ)*γ/(2*d)= -1 ∧
      ModesW4b h O i ∧
      (let a := realInclusion m.a
       let A := (k h)⁻¹^2
       let Z := big95 h i
       let J := little95 h i
       let ρ := Z/δ Z
       let E := ρ*Z/(2*a)
       let T := ρ*δ J/J
       let V := ρ^2*δ^[2] Z/Z
       let U := ρ^2*δ^[2] J/J
       let F := ρ^3*δ^[3] Z/Z
       let L := ρ^3*δ^[3] J/J
       let G := a*ρ/(2*A*J)
       let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
         (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
         (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
       Edges139 O (extend133 h r σ) ∧ Limits140 O (extend133 h r σ) ∧
       Marks141 O (extend133 h r σ) ∧ Corrected141 O (extend133 h r σ) ∧
       GraphW4a O (extend133 h r σ) ∧ UnitsW4a O (extend133 h r σ) ∧
       ScalarW4b O (extend133 h r σ) ρ ∧
       Transport4c.Mixed O (intrinsic h) ρ E A (1/(A*Z)) (W h) ∧
       Transport4c.Rigid O E A (1/(A*Z)) (W h) ∧
       Drift4d.System O (intrinsic h) ρ (extend133 h r σ) ∧
       Drift4d.Expansion O (extend133 h r σ) ρ i m.a m.b m.lam r.K₀
         (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) ∧
       Drift4d.ExactSize O (intrinsic h) ρ A E (Drift4d.diffE (extend133 h r σ) ρ) ∧
       Drift4d.RankOne O (intrinsic h) A ∧ Drift4d.Cutoff O (intrinsic h) ρ ∧
       Drift4d.Ratio O (intrinsic h) ρ A E (1/(A*Z)) ∧
       Drift4d.Fixed O (intrinsic h) ρ co w ∧
       Face4h.Result O (extend133 h r σ) i m.a m.b m.lam r.K₀ (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) ∧
       Spectrum4j.TestResult O (intrinsic h) ρ (extend133 h r σ) m.a m.b m.lam r.K₀
         (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) ∧
       Spectrum4j.Table O (intrinsic h) ρ (extend133 h r σ) (Spectrum4j.chartRing (extend133 h r σ)) ∧
       Face4m.Slice O (intrinsic h) ρ (extend133 h r σ) m.a m.b m.lam r.K₀
         (r.p₂ 0) (r.p₂ 1) (r.p₂ 2))

theorem narrowW4m (rank : Algebra.trdeg ℂ (intrinsic h) = 3)
    (fin : FiniteOver (intrinsic h) (Coefficients h)) (rows : FieldRows h r) (sel : Selected80 h 4) : SurvivingW4m h r := by
  obtain ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,sol,nar,v1,t0,g1⟩ := narrow138 h r rows sel
  exact ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,z₃,u₃,st,hw,hu,ind,g,vert,nx,sm,fast,size,
    chart,pt,pZ,pJ,sys,branches,drive,drifts,sol,nar,v1,t0,g1,
    modesW4b h r chart pt drive v1 g,
    physicalW4m h r rank fin hu vert rows st hw ind chart pt drive pZ pJ v1 t0 g1 g⟩

end QSR.Integration.Ord.AxisField.Lower


namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase

theorem witness_fourW4m (w : Witness80 4) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
    Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧
    FieldRows h r ∧ Selected80 h 4 ∧ SurvivingW4m h r := by
  obtain ⟨Ω,B,p,ψ,u,dom,eq,qs,m,r,h,sec,rows,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,big,_,sel⟩ := w
  have rank : Algebra.trdeg ℂ (intrinsic h) = 3 := by
    rcases sel with ⟨z,_⟩|⟨z,_⟩|⟨z,_⟩
    · exact ((by decide : (4:Fin 7) ≠ 0) z).elim
    · exact ((by decide : (4:Fin 7) ≠ 1) z).elim
    · exact z
  exact ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,
    narrowW4m h r rank (big rank).1.2.2 rows sel⟩

end QSR.Integration


