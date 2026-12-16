import ExtendAD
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


variable [CharZero F] {s z w c x y : F} {a u C : ResidueField V} {A B : ℂ}

theorem centerInfinity (one : RankOne D w) (co : ConstantsIn V)
    (nz : z≠0) (sz : Reduces V z 0) (out : w∉V)
    (cc : c=algebraMap ℂ F B) (dw : D w= -c-w^2) :
    Center V D w⁻¹ z w c 1 1 0 := by
  obtain ⟨b,eq,_,sm⟩ := pole_inverse out
  have nw : w≠0 := by intro e;rw [e] at out;exact out V.zero_mem
  have ns := inv_ne_zero nw
  have p : Reduces V w⁻¹ 0 := ⟨b,eq_inv_of_mul_eq_one_left eq,sm⟩
  have t : Reduces V (w⁻¹^2*c) 0 := by
    rw [cc]
    simpa only [zero_pow (by decide : 2≠0),zero_mul] using (p.pow 2).mul (co.specialize B)
  have ds : Reduces V (D w⁻¹) 1 := by
    have u := t.add (Reduces.one V)
    rw [zero_add] at u
    convert u using 1
    rw [Derivation.leibniz_inv,smul_eq_mul,dw]
    field_simp
    <;> ring
  let E := (⊥ : IntermediateField ℂ F)
  have mw : w∈(IntermediateField.adjoin E {w⁻¹}).restrictScalars ℂ := by
    have r := inv_mem (IntermediateField.mem_adjoin_simple_self E w⁻¹)
    rwa [inv_inv] at r
  have g := onVariable (μ:=w⁻¹) one co ns p mw (by rw [mul_div_cancel_left₀ _ ns];exact ds)
    ns (as_member p)
  exact ⟨g,nz,sz,ds,by rw [inv_mul_cancel₀ nw];exact Reduces.one V,t,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩

theorem centerFinite (one : RankOne D w) (co : ConstantsIn V)
    (nz : z≠0) (sz : Reduces V z 0) (mw : w∈V)
    (nb : B≠0) (dw : D w= -algebraMap ℂ F B-w^2) :
    ∃ s a u C, Center V D s z w (algebraMap ℂ F B) a u C := by
  letI : CharZero (ResidueField V) := co.characteristic
  obtain ⟨A,rw⟩ := finiteStart one co nz sz mw
  let f := algebraMap ℂ F
  let e := putConstant co
  let t := w-f A
  have tn : t≠0 := by
    intro g
    apply one.tr
    exact sub_eq_zero.mp g ▸ (show IsAlgebraic ℂ (f A) from isAlgebraic_algebraMap A)
  have r : Reduces V t 0 := by
    have p := rw.sub (co.specialize A)
    rwa [sub_self] at p
  let E := (⊥ : IntermediateField ℂ F)
  let P := (IntermediateField.adjoin E {t}).restrictScalars ℂ
  have mb : w∈P := by
    have mt : t∈P := IntermediateField.mem_adjoin_simple_self E t
    have h := add_mem mt (P.algebraMap_mem A)
    exact (show t+f A=w from sub_add_cancel w (f A)) ▸ (show t+f A∈P from h)
  have dt : D t= -f B-w^2 := by
    unfold t f
    rw [map_sub,Derivation.map_algebraMap,sub_zero,dw]
  by_cases q : -B-A^2=0
  · have na : A≠0 := by
      intro h
      rw [h,zero_pow (by decide : 2≠0),sub_zero] at q
      exact neg_ne_zero.mpr nb q
    let m := -(A+A)
    have nm : m≠0 := by unfold m;rw [←two_mul];exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) na)
    let s := f m⁻¹
    have ns : s≠0 := (map_ne_zero f).mpr (inv_ne_zero nm)
    have ms := co.specialize m⁻¹
    have ds : Reduces V (s*D t/t) 1 := by
      have rel : D t= -(w+f A)*t := by
        have q0 := congrArg f q
        simp only [map_sub,map_neg,map_pow,map_zero] at q0
        rw [dt]
        unfold t
        linear_combination q0
      rw [rel,←mul_assoc,mul_div_cancel_right₀ _ tn]
      have a := ms.mul (rw.add (co.specialize A)).neg
      have e : ((-(A+A))⁻¹)* (-(A+A))=1 := inv_mul_cancel₀ nm
      unfold m at a
      rwa [←map_add,←map_neg,←map_mul,e,map_one] at a
    have g := onVariable (μ:=s) one co tn r mb ds ns (as_member ms)
    refine ⟨s,0,e m⁻¹*e A,e m⁻¹^2*e B,g,nz,sz,?_,ms.mul rw,
      (ms.pow 2).mul (co.specialize B),.inr (.inl ⟨rfl,?_,?_,mw⟩)⟩
    · unfold s f
      rw [Derivation.map_algebraMap]
      exact Reduces.zero V
    · have v := congrArg e (inv_mul_cancel₀ nm)
      rw [map_one,map_mul] at v
      have em : e m= -(e A+e A) := by unfold m;rw [map_neg,map_add]
      rw [em] at v
      linear_combination -v
    · have v := congrArg e q
      simp only [map_sub,map_neg,map_pow,map_zero] at v
      linear_combination -(e m⁻¹)^2*v
  let m := -B-A^2
  let s := f m⁻¹*t
  have ns : s≠0 := mul_ne_zero ((map_ne_zero f).mpr (inv_ne_zero q)) tn
  have p : Reduces V s 0 := by
    simpa only [mul_zero] using (co.specialize m⁻¹).mul r
  have e0 : Reduces V (f m⁻¹*D t) 1 := by
    rw [dt]
    have u := (co.specialize m⁻¹).mul ((co.specialize B).neg.sub (rw.pow 2))
    have eq : (-B-A^2)⁻¹*(-B-A^2)=1 := inv_mul_cancel₀ q
    unfold m at u
    rwa [←map_pow,←map_neg (putConstant co),←map_sub,←map_mul,eq,map_one] at u
  have ds : Reduces V (s*D t/t) 1 := by
    unfold s
    rw [mul_right_comm,mul_div_cancel_right₀ _ tn]
    exact e0
  have g := onVariable (μ:=s) one co tn r mb ds ns (as_member p)
  refine ⟨s,1,0,0,g,nz,sz,?_,smallMul p mw,?_,.inl ⟨rfl,rfl,rfl,mw⟩⟩
  · unfold s f
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_algebraMap,mul_zero,add_zero]
    exact e0
  · simpa only [zero_pow (by decide : 2≠0),zero_mul] using (p.pow 2).mul (co.specialize B)

end EqualAD
end QSR.Integration.Ord.AxisField.Lower
