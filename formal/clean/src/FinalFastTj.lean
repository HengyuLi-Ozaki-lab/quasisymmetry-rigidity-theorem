import ModesTj
import BoundFastTj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FractionTj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x FastGe
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {r : Remaining} {w t : ℂ}

theorem square (g : FreeTb h r O w t) (rows : FieldRows h r) : t^2=(tcE m r:ℂ) := by
  obtain ⟨_,_,e⟩ := ratio_one rows g.st (by
    intro ht;exact g.nt ((putConstant g.co).injective (ht.trans (map_zero _).symm)))
  exact (putConstant g.co).injective (by rw [map_pow];exact e)

theorem Scale.kill (p : Scale h O) (sm : Reduces O ((k h)⁻¹*p.z) 0)
    {S U V : ℂ} (g : FreeTb h r O w t) (rows : FieldRows h r) (hq : r.p₂ 1=0)
    (W₀ : p.Jet (W h) w S) (X₀ : p.Jet (X h) w U) (T₀ : p.Jet (torque h/k h) t V) :
    S=0 ∧ U=0 ∧ V=0 := by
  have zS := Scale.shearZero g W₀ X₀ T₀
  subst S
  refine ⟨rfl,?_⟩
  by_contra bad
  have nn : U≠0 ∨ V≠0 := not_and_or.mp bad
  obtain ⟨q,eq,low,hi₀,q2⟩ := p.range sm
  have tt := square g rows
  have o := g.labels rows
  have f := Scale.allowed g rows W₀ X₀ T₀ q eq q2 nn
  rcases p with ⟨D,j,z,co,d,uj,P,hd⟩
  change Allowed d t w U V at f
  change d=(q:ℂ) at eq
  change (j:ℚ)-1<q at low
  change q<(j:ℚ) at hi₀
  have jpos := P.pos
  change 0<j at jpos
  rcases f with ⟨rfl,ts,A,na,rfl,rfl⟩|⟨rfl,ts,A,na,rfl,rfl⟩
  · have e : (3/5:ℚ)=q := by apply Rat.cast_injective (α:=ℂ);push_cast;exact eq
    have sj : (j:ℚ)<2 := by linarith
    have jj : j=1 := by
      have : j<2 := by exact_mod_cast sj
      omega
    subst j
    exact lo g rows o hq tt ts na hd P W₀ X₀ T₀
  · have e : (3/2:ℚ)=q := by apply Rat.cast_injective (α:=ℂ);push_cast;exact eq
    have sj : 1<(j:ℚ) := by linarith
    have jj : j=2 := by
      have : 1<j := by exact_mod_cast sj
      omega
    subst j
    exact hi g rows o hq tt ts na hd P W₀ X₀ T₀

def OrderTwo (h : Ready u m) (O : ValuationSubring K) : Prop :=
  let D := partialD (k h)⁻¹
  Normal0as.Bound O D 3 (W h) ∧ Normal0as.Bound O D 3 (X h) ∧ Normal0as.Bound O D 3 (torque h/k h)

theorem orderTwo (g : FreeTb h r O w t) (rows : FieldRows h r) (hq : r.p₂ 1=0) :
    OrderTwo h O := by
  let I := intrinsic h
  let D := partialD (k h)⁻¹
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  let v : Fin 3 → K := ![W h, X h, torque h/k h]
  let f : Fin 3 → ResidueField O := ![putConstant g.co w, putConstant g.co w, putConstant g.co t]
  have mv : ∀ i, v i∈intrinsic h := by
    intro i;fin_cases i
    · exact l (first_coords h).2.1
    · exact l (first_coords h).2.2.2
    · exact div_mem (torsion_mem h) (intrinsic_jets h 0).1
  have rv : ∀ i, Reduces O (v i) (f i) := by
    intro i;fin_cases i
    · exact g.st.base.shear
    · exact g.st.rx
    · exact g.st.rt
  obtain ⟨c,hd⟩ := clock g
  have b : ∀ i, Normal0as.Bound O D 3 (v i) := by
    apply Normal0as.boundedTwo c mv rv
    intro j z q P uj sm b M i
    obtain ⟨d,_,ed⟩ := P.good
    letI : CharZero (ResidueField O) := g.co.characteristic
    have ee : q=putConstant g.co (d:ℂ) := by rw [map_ratCast];exact ed
    rw [ee] at P
    let p : Scale h O := ⟨D,j,z,g.co,d,uj,P,hd⟩
    have spec (i : Fin 3) : ∃ v' : ℂ, b i=putConstant g.co v' := by
      have a := (M i).top
      obtain ⟨x,y⟩ := FastGi.residue_lift g.st.base
        (div_mem (P.iter (mv i) j) P.mz) P.ms P.ns P.ts (as_member a)
      exact ⟨x,a.unique y⟩
    obtain ⟨S,eS⟩ := spec 0
    obtain ⟨U,eU⟩ := spec 1
    obtain ⟨V,eV⟩ := spec 2
    obtain ⟨s₀,u₀,v₀⟩ := Scale.kill p sm g rows hq
      (S:=S) (U:=U) (V:=V) (by have z := M 0;rw [eS] at z;exact z) (by have z := M 1;rw [eU] at z;exact z) (by have z := M 2;rw [eV] at z;exact z)
    fin_cases i
    · exact eS.trans (by rw [s₀,map_zero])
    · exact eU.trans (by rw [u₀,map_zero])
    · exact eV.trans (by rw [v₀,map_zero])
  exact ⟨b 0,b 1,b 2⟩

end QSR.Integration.Ord.AxisField.Lower.FractionTj
