import Normalize96
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Points96 (O : ValuationSubring K) (η : K) (i : ℂ) (u₁ z₂ u₂ γ : ResidueField O) :=
  let J := little95 h i
  let Z := big95 h i
  Reduces O (η*δ J/J) u₁ ∧ Reduces O (η^2*δ (δ Z)/Z) z₂ ∧
  Reduces O (η^2*δ (δ J)/J) u₂ ∧ Reduces O (η/((k h)⁻¹^2*J)) γ

theorem phase96 (rows : FieldRows h r) {w v b d : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η / (k h)⁻¹^2) 0)
    (vert : Vertical71 h O η) (size : Size94 h r O η) {i : ℂ}
    (chart : Chart95 h r O co v η i b d) {u₁ z₂ u₂ γ : ResidueField O}
    (pt : Points96 h O η i u₁ z₂ u₂ γ) :
    2*(z₂+2*d*u₁+u₂)+putConstant co (m.a:ℂ)*d*γ=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  obtain ⟨_,_,nb,_,_,hb,hd,_,_,fac,nZ,nJ,rZ,_,_,rate,_⟩ := chart
  obtain ⟨s₁,r₂,s₂,rg⟩ := pt
  have fr := force94 h r rows co st g hw hu nx hb nb sm vert.1 hd
  exact normalize96 (inv_ne_zero (show k h ≠ 0 from inc_ne (curvature_nonzero h)))
    nZ nJ fac nb na vert.1 g.tiny hw (g.log _ size.1) rZ rate s₁ r₂ s₂ rg fr

theorem measured_phase96 (rows : FieldRows h r) (sel : Selected80 h 4) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K)
      (i : ℂ) (b d u₁ z₂ u₂ γ : ResidueField O),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 4 ∧
      Size94 h r O η ∧ Chart95 h r O co v η i b d ∧ Points96 h O η i u₁ z₂ u₂ γ ∧
      2*(z₂+2*d*u₁+u₂)+putConstant co (m.a:ℂ)*d*γ=0 := by
  obtain ⟨O,co,w,v,η,i,b,d,st,hw,hu,ind,g,vert,nx,sm,fast,size,chart⟩ :=
    measured_chart95 h r rows sel
  have obtainRed (x : K) (hx : x ∈ O) : ∃ a, Reduces O x a :=
    ⟨_,Reduces.self (⟨_,hx⟩:O)⟩
  have data := chart
  obtain ⟨_,_,_,_,_,_,_,_,mJ,_,_,_,_,_,bd,_,jets,jetsJ,_⟩ := data
  obtain ⟨u₁,s₁⟩ := obtainRed _ (g.log _ mJ)
  obtain ⟨z₂,r₂⟩ := obtainRed _ (jets 2)
  obtain ⟨u₂,s₂⟩ := obtainRed _ (jetsJ 2)
  obtain ⟨γ,rg⟩ := obtainRed _ bd
  have pt : Points96 h O η i u₁ z₂ u₂ γ := ⟨s₁,r₂,s₂,rg⟩
  exact ⟨O,co,w,v,η,i,b,d,u₁,z₂,u₂,γ,st,hw,hu,ind,g,vert,nx,sm,fast,size,chart,pt,
    phase96 h r rows co st g hw hu nx sm vert size chart pt⟩

end QSR.Integration.Ord.AxisField.Lower
