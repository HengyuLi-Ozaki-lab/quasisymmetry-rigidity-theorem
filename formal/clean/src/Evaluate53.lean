import Word53
import Symbol53

/-! Evaluate the homogeneous part in the actual function field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}


theorem reduce_short {F : Type} [Field F] {O : ValuationSubring F}
    {a b l k j u v w e r i q : F}
    {a' b' l' k' j' u' v' w' e' r' i' q' : ResidueField O}
    (ha : Reduces O a a')
    (hb : Reduces O b b')
    (hl : Reduces O l l')
    (hk : Reduces O k k')
    (hj : Reduces O j j')
    (hu : Reduces O u u')
    (hv : Reduces O v v')
    (hw : Reduces O w w')
    (he : Reduces O e e')
    (hr : Reduces O r r')
    (hi : Reduces O i i')
    (hq : Reduces O q q') :
    Reduces O (shortG a b l k j u v w e r i q) (shortG a' b' l' k' j' u' v' w' e' r' i' q') := by
  obtain ⟨a,rfl,rfl⟩ := ha
  obtain ⟨b,rfl,rfl⟩ := hb
  obtain ⟨l,rfl,rfl⟩ := hl
  obtain ⟨k,rfl,rfl⟩ := hk
  obtain ⟨j,rfl,rfl⟩ := hj
  obtain ⟨u,rfl,rfl⟩ := hu
  obtain ⟨v,rfl,rfl⟩ := hv
  obtain ⟨w,rfl,rfl⟩ := hw
  obtain ⟨e,rfl,rfl⟩ := he
  obtain ⟨r,rfl,rfl⟩ := hr
  obtain ⟨i,rfl,rfl⟩ := hi
  obtain ⟨q,rfl,rfl⟩ := hq
  exact ⟨_,short_map O.subtype a b l k j u v w e r i q,short_map (residue O) a b l k j u v w e r i q⟩

variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

noncomputable def measuredG (e : K) : K :=
  let t := (X h)⁻¹
  shortG (algebraMap ℂ K (m.a:ℂ)) (algebraMap ℂ K (m.b:ℂ)) (algebraMap ℂ K (m.lam:ℂ))
    (k h) (j h) (δ (j h)) (t*δ (δ (j h))) (t^2*e*δ (δ (δ (j h)))) e
    (normJet h e 2 (k h)/k h) (normJet h e 3 (k h)/k h) (normJet h e 4 (k h)/k h)

theorem measured_symbol (rows : FieldRows h r) (branch : VelocityThree h)
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {e : O} {v : ResidueField O} (jet : CurvJet h e 2 v)
    (chart : e = 1 ∨ residue O e = 0 ∧ v = 1) :
    ∃ z : ResidueField O, Reduces O (measuredG h e) z ∧ z ≠ 0 := by
  letI : CharZero (ResidueField O) := residue_charZero base
  obtain ⟨i,q,hi,hq,_,rp,rd,bad,_⟩ := missing_g h r rows branch base out small jet chart
  obtain ⟨d2,d3,_⟩ := measured_shear h branch base out small jet hi
  have lo : ConstantsIn O := fun c => base _ ((Coefficients h).algebraMap_mem c)
  obtain ⟨kc,wc,_,dj,_⟩ := coeff_coords h
  have jc := (shear_first h kc wc).1
  have val := reduce_short (lo.specialize (m.a:ℂ)) (lo.specialize (m.b:ℂ))
    (lo.specialize (m.lam:ℂ)) (Reduces.self (⟨_,base _ kc⟩ : O))
    (Reduces.self (⟨_,base _ jc⟩ : O)) (Reduces.self (⟨_,base _ dj⟩ : O))
    (Reduces.self (⟨_,d2⟩ : O)) (Reduces.self (⟨_,d3⟩ : O)) (Reduces.self e) jet hi hq
  refine ⟨_,val,?_⟩
  rw [short_value _ _ _ _ _ _ _ _ rp rd]
  have ha := (map_ne_zero (putConstant lo)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact mul_ne_zero (mul_ne_zero (by norm_num) ha) bad

theorem no_small_g (rows : FieldRows h r) (branch : VelocityThree h)
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {e : O} {v : ResidueField O} (jet : CurvJet h e 2 v)
    (chart : e = 1 ∨ residue O e = 0 ∧ v = 1) :
    ¬ ∃ z ∈ O, measuredG h e = (X h)⁻¹ * z := by
  obtain ⟨_,val,nz⟩ := measured_symbol h r rows branch base out small jet chart
  rintro ⟨z,hz,eq⟩
  rw [eq] at val
  exact nz ((val.unique (small.mul (Reduces.self (⟨z,hz⟩ : O)))).trans (zero_mul _))

def SymbolBlock : Prop :=
  ∃ (O : ValuationSubring K) (e : O) (v : ResidueField O),
    (∀ z ∈ Coefficients h, z ∈ O) ∧ X h ∉ O ∧ Reduces O (X h)⁻¹ 0 ∧
    e ≠ 0 ∧ CurvJet h e 2 v ∧ (e = 1 ∨ residue O e = 0 ∧ v = 1) ∧
    (∃ z : ResidueField O, Reduces O (measuredG h e) z ∧ z ≠ 0) ∧
    ¬ ∃ z ∈ O, measuredG h e = (X h)⁻¹ * z

theorem symbol_block (rows : FieldRows h r) (branch : VelocityThree h) : SymbolBlock h := by
  obtain ⟨O,e,v,base,out,small,ne,jet,chart⟩ := strict_spot h branch
  exact ⟨O,e,v,base,out,small,ne,jet,chart,
    measured_symbol h r rows branch base out small jet chart,
    no_small_g h r rows branch base out small jet chart⟩

end QSR.Integration.Ord.AxisField.Lower
