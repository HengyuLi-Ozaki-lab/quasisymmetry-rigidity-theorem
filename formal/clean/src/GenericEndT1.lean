import AbstractT1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 5000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

namespace PackT

noncomputable def tableT1 {F : Type} [Field F] (e f i j w a b l p q r u t : F) (n : ℕ) :=
  if n=3 then e else if n=4 then f else if n=5 then i else if n=6 then j else if n=7 then w else if n=8 then a else if n=9 then b else if n=10 then l else if n=11 then p else if n=12 then q else if n=13 then r else if n=14 then u else if n=15 then t else if n=16 then a⁻¹ else 1

theorem normalQuadT1 {F : Type} [Field F] (a b l p q r w : F) (na : a≠0) :
    quadN1r a b l p q r w 0 =
     16*0^2-36*0*w+(12-(4*p-2*b*r/a-b*l))*w^2-6*b*q*w+a*b*(2*p+b*l-5)-4*b^2*r := by
  unfold quadN1r
  field_simp
  ring

theorem tableBoundT1 {O : ValuationSubring K} {e f i j w a b l p q r u t : K}
    (me : e∈O) (mf : f∈O) (mi : i∈O) (mj : j∈O) (mw : w∈O) (ma : a∈O) (mb : b∈O) (ml : l∈O) (mp : p∈O) (mq : q∈O) (mr : r∈O) (mu : u∈O) (mt : t∈O) (mai : a⁻¹∈O) :
    ∀ n, tableT1 e f i j w a b l p q r u t n∈O := by
    intro n
    unfold tableT1
    by_cases h3 : n=3
    · rw [if_pos h3]; exact me
    rw [if_neg h3]
    by_cases h4 : n=4
    · rw [if_pos h4]; exact mf
    rw [if_neg h4]
    by_cases h5 : n=5
    · rw [if_pos h5]; exact mi
    rw [if_neg h5]
    by_cases h6 : n=6
    · rw [if_pos h6]; exact mj
    rw [if_neg h6]
    by_cases h7 : n=7
    · rw [if_pos h7]; exact mw
    rw [if_neg h7]
    by_cases h8 : n=8
    · rw [if_pos h8]; exact ma
    rw [if_neg h8]
    by_cases h9 : n=9
    · rw [if_pos h9]; exact mb
    rw [if_neg h9]
    by_cases h10 : n=10
    · rw [if_pos h10]; exact ml
    rw [if_neg h10]
    by_cases h11 : n=11
    · rw [if_pos h11]; exact mp
    rw [if_neg h11]
    by_cases h12 : n=12
    · rw [if_pos h12]; exact mq
    rw [if_neg h12]
    by_cases h13 : n=13
    · rw [if_pos h13]; exact mr
    rw [if_neg h13]
    by_cases h14 : n=14
    · rw [if_pos h14]; exact mu
    rw [if_neg h14]
    by_cases h15 : n=15
    · rw [if_pos h15]; exact mt
    rw [if_neg h15]
    by_cases h16 : n=16
    · rw [if_pos h16]; exact mai
    rw [if_neg h16]
    exact O.one_mem
  

theorem leftDisplayT1 {F : Type} [Field F] (e f i j w a b l p q r u t : F) :
    displayT1 (tableT1 e f i j w a b l p q r u t) a lhsCodeT1 =
    headT1 e 1 (e*f*i-4) (1+e*f*j) w a b l p q r u t := by rfl

theorem rightDisplayT1 {F : Type} [Field F] (e f i j w a b l p q r u t : F) (na : a≠0) :
    let σ := tableT1 e f i j w a b l p q r u t
    displayT1 σ a rhsCodeT1 =
    e*f*(-11520*(i+4*j)+e*displayT1 σ a errCodeT1)+
      e^2*(-9216*(quadN1r a b l p q r w 0+a*b+2*w^2)) := by
  intro σ
  rw [normalQuadT1 _ _ _ _ _ _ _ na]
  rfl

theorem expansionFastT1 : ExpansionT1 := by
  intro O e f i j w a b l p q r u t me mf mi mj mw ma mb ml mp mq mr mu mt mai na
  let σ := tableT1 e f i j w a b l p q r u t
  have h : ∀ n, σ n∈O := tableBoundT1 me mf mi mj mw ma mb ml mp mq mr mu mt mai
  have nz : basis σ≠0 := by change (1:K)*1≠0; norm_num
  have key : σ 16=a⁻¹ := rfl
  have ok : displayT1 σ a errCodeT1∈O := by
    rw [display_eqT1 key]
    exact integralT1 h errCodeT1 ringCodeT1
  refine ⟨_,ok,?_⟩
  exact (leftDisplayT1 e f i j w a b l p q r u t).symm.trans
    ((display_eqT1 key lhsCodeT1).trans ((pval_equal σ nz lhsCodeT1 rhsCodeT1 smallCodeT1).trans
      ((display_eqT1 key rhsCodeT1).symm.trans (rightDisplayT1 e f i j w a b l p q r u t na))))

end PackT

end QSR.Integration.Ord.AxisField.Lower
