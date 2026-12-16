import Relations82
import Slope82
import Short82
import Long82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

def Certificates82 : Prop :=
  check82 4 2 (runCode rem82P0) = true ∧ check82 4 3 (runCode rem82P1) = true ∧
  check82 4 4 (runCode rem82P2) = true ∧ check82 4 3 (runCode rem82H0) = true ∧
  check82 4 4 (runCode rem82G0) = true ∧ check82 4 5 (runCode rem82G1) = true ∧
  check82 10 4 (runCode rem82B0) = true

theorem vanish_line82 {F : Type} [Field F] [CharZero F]
    {i x y p C f q z r E : F}
    (J : 2*(i*z+r) = -9*i*p^2*E) (A : 2*(i*f+q) = -p*(8*x+i*y)*E)
    (dz : z= -p^2*E)
    (eq : 2*C+2*x*f+2*y*q-i*p*(7*x^2+6*i*x*y-2*y^2)*E=0)
    (rel : 16*f = i*E*p*(37*x-18*i*y)) (he : E=0) :
    C=0 ∧ f=0 ∧ q=0 ∧ z=0 ∧ r=0 := by
  subst E
  have ff : f=0 := by rw [mul_zero,zero_mul,zero_mul] at rel; exact (mul_eq_zero.mp rel).resolve_left (by norm_num)
  rw [mul_zero] at dz
  subst z f
  have qq : q=0 := by linear_combination A/2
  have rr : r=0 := by linear_combination J/2
  subst q r
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  linear_combination eq/2

theorem no_mode_five82 {w v : ResidueField O} (rows : FieldRows h r)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O η) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (mw : δ (W h) ∈ O) (nx : X h ≠ 0) (sm : Reduces O (η / (k h)⁻¹^2) 0)
    (vert : Vertical71 h O η) (fast : Fast80 h O co η v 5)
    (cert : Certificates82) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨b,d,f,z,q,t,l,_,hb,hd,hf,hz,hs,ds,hp,hq,ht,_,_,_,_,_,_,_,hl,_,_,mode⟩ := fast
  rcases mode with ⟨b3,_⟩ | ⟨b4,_⟩ | ⟨_,nb,nn,ff,qq,zz,tt,ll,null⟩ | ⟨b6,_⟩
  · exact (by decide : (5 : Fin 7) ≠ 3) b3
  · exact (by decide : (5 : Fin 7) ≠ 4) b4
  swap
  · exact (by decide : (5 : Fin 7) ≠ 6) b6
  subst q z t f l
  let a := putConstant co (m.a:ℂ)
  let p := (-2:ResidueField O)
  let x := 2*a/b
  let y := -2*v
  let i := x*d/p
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have np : p ≠ 0 := by unfold p;norm_num
  have n0 : (x*d)^2+p^2=0 := by rw [mul_pow];exact null
  have ii : i^2 = -1 := by
    unfold i
    rw [div_pow,div_eq_iff (pow_ne_zero 2 np)]
    linear_combination n0
  have ip : x*d = i*p := (div_mul_cancel₀ _ np).symm
  have Kz := hz
  have Wq := hq
  have Wt := ht
  rw [← mul_zero d] at Kz
  rw [← mul_zero y] at Wq
  rw [← mul_zero p] at Wt
  obtain ⟨hk5,hw5⟩ := fifth81 h g nx hd hf Kz hp Wq Wt
  obtain ⟨ix,id,if',iz,iM,jp,iq,it,iN⟩ := norm81 h co nx nb hb hd hf Kz hk5 hp Wq Wt hw5
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0)] at if' iz iM iq it iN
  obtain ⟨σ,C,F₂,Q₂,F₃,Q₃,M,N,E,ns,ss,hc,h₂,v₂,h₃,v₃,h₄,v₄,he,slots,nonzero⟩ :=
    direction82 h r g sm (slots81 h r co st g hw hu nx hb nb) co id jp n0 if' iq iz it iM iN
  obtain ⟨u,_⟩ := krates79 h co g vert.1 nx nb hb hd hf hl
  obtain ⟨_,dy,_⟩ := wrates79 h g hw mw hs ds hp hq hl
  change Pair74 h O η 1 x (x*d) at u
  change Reduces O (η*hor81 h 1) (x*d) at id
  rw [ip] at u id
  obtain ⟨c₁,c₂,c₃,c₄,c₅,c₆,c₇⟩ := cert
  obtain ⟨p0,p1,p2,h0,g0,g1,B0⟩ := relations82 h r rows co st ns ss slots hw ix hs id jp
    hc h₂ v₂ h₃ v₃ h₄ v₄ he c₁ c₂ c₃ c₄ c₅ c₆ c₇
  obtain ⟨J,A,dz,dM,dN,eq⟩ := short82 na ii np nn p0 p1 p2 h0 g0 g1
  have rel := long82 na ii np nn B0 J A dz dM dN eq
  have e0 := slope82 h co g vert.1 hl np ii rfl u dy he h₂ h₃ rel dz
  obtain ⟨c0,f0,q0,z0,r0⟩ := vanish_line82 J A dz eq rel e0
  exact nonzero ⟨c0,f0,q0,z0,r0,dM,dN,e0⟩

theorem no_selected_five82 (rows : FieldRows h r)
    (cert : Certificates82) : ¬ Selected80 h 5 := by
  rintro (⟨e,_⟩|⟨e,_⟩|⟨_,O,co,w,v,η,st,hw,hu,_,_,g,_,fast,base,_,nx,_,_,_,_,rest⟩)
  · exact (by decide : (5 : Fin 7) ≠ 0) e
  · exact (by decide : (5 : Fin 7) ≠ 1) e
  rcases rest with ⟨e,_⟩|⟨sm,mode⟩
  · exact (by decide : (5 : Fin 7) ≠ 2) e
  exact no_mode_five82 h r rows co st g hw hu (physical_W67 h base st) nx sm (fast sm).1 mode cert

end QSR.Integration.Ord.AxisField.Lower
