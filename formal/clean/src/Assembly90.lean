import Pole90
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K}

def Observation90 (O : ValuationSubring K) (co : ConstantsIn O)
    (w v : ResidueField O) (η : K) (p : ResidueField O) (σ : K)
    (y : Fin 13 → ResidueField O) : Prop :=
  Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
  (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
   AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
  X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 3 ∧
  Speed83 h O η (eps83 h) ∧ Reduces O (vt83 h 0) 0 ∧
  (∀ i, i≤6 → PairBound84 h O (eps83 h) i) ∧ Centre89 h O ∧
  Reduces O (Y90 h) 0 ∧ 2*p^2=1 ∧ Reduces O (nu90 h) p ∧
  Direction90 O (errors90 h) σ y

def Required90 (co : ConstantsIn O) (w p : ResidueField O) (y : Fin 13 → ResidueField O) :=
  Rows90 (putConstant co (m.a:ℂ)) w (putConstant co (m.lam:ℂ)) p y

theorem denied90 {co : ConstantsIn O} {w v p : ResidueField O} {σ : K}
    {y : Fin 13 → ResidueField O} (obs : Observation90 h O co w v η p σ y) :
    ¬ Required90 (m:=m) co w p y := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  obtain ⟨_,_,_,ind,_,_,_,_,_,_,_,_,_,_,hp,_,dir⟩ := obs
  have hi : AlgebraicIndependent ℂ ![w,v] := ind
  have nw : w ≠ 0 := by
    have tr : Transcendental ℂ w := hi.transcendental 0
    intro e
    rw [e] at tr
    exact tr isAlgebraic_zero
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact obstruction90 hp na nw dir

theorem measured_obstruction90 (rows : FieldRows h r) (sel : Selected80 h 3) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K)
      (p : ResidueField O) (σ : K) (y : Fin 13 → ResidueField O),
      Observation90 h O co w v η p σ y ∧ ¬ Required90 (m:=m) co w p y := by
  obtain ⟨O,co,w,v,η,st,hw,hu,ind,g,vert,nx,sm,fast,s,sy,bd,centre⟩ :=
    measured_centre89 h r rows sel
  have hy := vertical90 h r co st g (as_member hw) (as_member hu) s.bs
  obtain ⟨p,σ,y,hp,nu,d⟩ := normalize90 h co hy s.es s.en centre
  have obs : Observation90 h O co w v η p σ y :=
    ⟨st,hw,hu,ind,g,vert,nx,sm,fast,s,sy,bd,centre,hy,hp,nu,d⟩
  exact ⟨O,co,w,v,η,p,σ,y,obs,denied90 h obs⟩

end QSR.Integration.Ord.AxisField.Lower
