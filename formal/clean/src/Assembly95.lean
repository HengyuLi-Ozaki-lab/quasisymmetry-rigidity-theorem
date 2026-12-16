import Factor95
import Rate95
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 10500000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


def Chart95 (O : ValuationSubring K) (co : ConstantsIn O) (v : ResidueField O)
    (η : K) (i : ℂ) (b d : ResidueField O) : Prop :=
  let x := 2*putConstant co (m.a:ℂ)/b
  let Z := big95 h i
  let J := little95 h i
  i^2 = -1 ∧ putConstant co i * (-2*v) = x ∧ b ≠ 0 ∧ x ≠ 0 ∧ d ≠ 0 ∧
  Reduces O ((X h)⁻¹ / (k h)⁻¹^2) b ∧
  Reduces O ((X h)⁻¹*η*((k h)⁻¹*δ^[2] (k h))) d ∧
  Z ∈ intrinsic h ∧ J ∈ intrinsic h ∧ Z * J = disc94 h r ∧ Z ≠ 0 ∧ J ≠ 0 ∧
  Reduces O ((k h)⁻¹^2*Z) (2*x) ∧ Reduces O ((k h)⁻¹^2*J) 0 ∧
  η / ((k h)⁻¹^2*J) ∈ O ∧ Reduces O (η*δ Z/Z) d ∧
  (∀ n : ℕ, η^n * δ^[n] Z / Z ∈ O) ∧
  (∀ n : ℕ, η^n * δ^[n] J / J ∈ O) ∧ Pair74 h O η 1 (2*x) ((2*x)*d)

theorem chart95 {w v : ResidueField O} (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η) (hw : Reduces O (W h) w)
    (nx : X h ≠ 0) (vert : Vertical71 h O η) (fast : Fast80 h O co η v 4)
    (size : Size94 h r O η) :
    ∃ (i : ℂ) (b d : ResidueField O), Chart95 h r O co v η i b d := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨b,d,f,z,q,t,l,_,hb,hd,hf,_,hs,_,_,_,_,_,_,_,_,_,_,_,hl,_,db,mode⟩ := fast
  rcases mode with ⟨b3,_⟩ | ⟨_,nb,null,_⟩ | ⟨b5,_⟩ | ⟨b6,_⟩
  · exact False.elim ((by decide : (4 : Fin 7) ≠ 3) b3)
  · have nd : d ≠ 0 := fun z => nb (db.mp z)
    have na : putConstant co (m.a:ℂ) ≠ 0 :=
      (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    let x := 2*putConstant co (m.a:ℂ)/b
    have nz : x ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero na) nb
    obtain ⟨i,hi,is,mZ,mJ,fac,nZ,nJ,rZ,rJ,bd⟩ := factor95 h r co st hw hb nb hs null size
    have u : Pair74 h O η 1 x (x*d) := (krates79 h co g vert.1 nx nb hb hd hf hl).1
    have dx : Pair74 h O η 1 (2*x) ((2*x)*d) := by
      simpa only [Nat.cast_ofNat,mul_assoc] using u.num 2
    have rate := rate95 h g vert.1 mZ (mul_ne_zero two_ne_zero nz) rZ dx
    exact ⟨i,b,d,hi,is,nb,nz,nd,hb,hd,mZ,mJ,fac,nZ,nJ,rZ,rJ,bd,rate,g.jets _ mZ,g.jets _ mJ,dx⟩
  · exact False.elim ((by decide : (4 : Fin 7) ≠ 5) b5)
  · exact False.elim ((by decide : (4 : Fin 7) ≠ 6) b6)

theorem measured_chart95 (rows : FieldRows h r) (sel : Selected80 h 4) :
    ∃ (O : ValuationSubring K) (co : ConstantsIn O) (w v : ResidueField O) (η : K)
      (i : ℂ) (b d : ResidueField O),
      Reduces O (k h)⁻¹ 0 ∧ Reduces O (W h) w ∧ Reduces O (U h) v ∧
      (letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
       AlgebraicIndependent ℂ ![w,v]) ∧ Tangent69 h O η ∧ Vertical71 h O η ∧
      X h ≠ 0 ∧ Reduces O (η/(k h)⁻¹^2) 0 ∧ Fast80 h O co η v 4 ∧
      Size94 h r O η ∧ Chart95 h r O co v η i b d := by
  obtain ⟨O,co,w,v,η,st,hw,hu,ind,g,vert,nx,sm,fast,size⟩ := measured_size94 h r rows sel
  obtain ⟨i,b,d,chart⟩ := chart95 h r co st g hw nx vert fast size
  exact ⟨O,co,w,v,η,i,b,d,st,hw,hu,ind,g,vert,nx,sm,fast,size,chart⟩

end QSR.Integration.Ord.AxisField.Lower
