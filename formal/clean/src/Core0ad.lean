import ReadR00ad
import ReadH00ad
import Bound0ad
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Triple0ac
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGd Faint0ab
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}

theorem vanishPair {F : Type} [Field F] [CharZero F] (φ : ℝ →+* F)
    {a v j c : F} {l q : ℝ}
    (na : a≠0) (nv : v-1≠0) (nt : 42-28*v≠0) (sj : j^2= -1)
    (eqR : coreR0 a (φ l) (φ q) v j c =0)
    (eqH : coreH0 a (φ l) (φ q) v j c =0) :
    c=0 ∧ l=0 ∧ q=0 := by
  unfold coreR0 at eqR
  unfold coreH0 at eqH
  have er := (mul_eq_zero.mp eqR).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) na) nv)
  have eh := (mul_eq_zero.mp eqH).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 na)) nv)
  have cz : c=0 := by
    apply (mul_eq_zero.mp (show (42-28*v)*c=0 by
      linear_combination eh+j*er-(8*c*(v-1)+6*φ q)*sj)).resolve_left nt
  rw [cz,show (34-20*v)*0=(0:F) by ring,zero_add] at eh
  have z : (l^2)^2+(6*q)^2=0 := by
    apply φ.injective
    rw [map_add,map_pow,map_pow,map_pow,map_mul,map_ofNat,map_zero,
      eq_neg_of_add_eq_zero_right eh,neg_sq,mul_pow,sj]
    ring
  have h1 := sq_nonneg (l^2)
  have h2 := sq_nonneg (6*q)
  have zl : l^2=0 := sq_eq_zero_iff.mp (by linarith only [h1,h2,z])
  have zq : 6*q=0 := sq_eq_zero_iff.mp (by linarith only [h1,h2,z])
  exact ⟨cz,sq_eq_zero_iff.mp zl,by linarith⟩

theorem Weak.gone (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι) :
    Reduces O (Vt h i/e) 0 ∧ m.lam=0 ∧ r.p₂ 1=0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have van : (0:ℕ)≠0 → m.lam=0 ∧ r.p₂ 1=0 := fun n => (n rfl).elim
  have bm := f.lower r rows 0 (.inl rfl) van
  obtain ⟨v,hv⟩ : ∃ v, Reduces O (Vt h i/(e*k h^0)) v := ⟨_,Reduces.self (⟨_,bm⟩:O)⟩
  have na : putConstant f.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nv : ((ν-1:ℚ):ResidueField O)≠0 := Rat.cast_ne_zero.mpr (by linarith [f.lt])
  have nt : ((42-28*ν:ℚ):ResidueField O)≠0 := Rat.cast_ne_zero.mpr (by linarith [f.lt])
  push_cast at nv nt
  obtain ⟨eq,hq⟩ := vanishPair ((putConstant f.co).comp Complex.ofRealHom)
    (l:=m.lam) (q:=r.p₂ 1) na nv nt f.sqi (readR0 r rows f van hv) (readH0 r rows f van hv)
  rw [eq,pow_zero,mul_one] at hv
  exact ⟨hv,hq⟩

theorem Weak.deep (r : Remaining) (rows : FieldRows h r) (f : Weak h O e i ν ι) :
    m.lam=0 ∧ r.p₂ 1=0 ∧ Vt h i/(e*k h^2)∈O := by
  obtain ⟨_,l,q⟩ := f.gone r rows
  exact ⟨l,q,f.lower r rows 2 (.inr rfl) (fun _ => ⟨l,q⟩)⟩

end QSR.Integration.Ord.AxisField.Lower.Triple0ac
