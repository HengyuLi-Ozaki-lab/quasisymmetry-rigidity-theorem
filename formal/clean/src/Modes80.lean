import Null80
import Regular80
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}
 {ε : K}


def Mode80 {F : Type} [Field F] (a b s p d f z q t l : F) (i : Fin 7) : Prop :=
  let x := 2*a/b
  (i=3 ∧ b=0 ∧ d=0 ∧ f=0 ∧ z=0 ∧ t=0) ∨
  (i=4 ∧ b≠0 ∧ x^2+s^2=0 ∧ s*d=p ∧ s*f=q ∧ s*z=t ∧ f = -l*d) ∨
  (i=5 ∧ b≠0 ∧ x^2+s^2≠0 ∧ f=0 ∧ q=0 ∧ z=0 ∧ t=0 ∧ l=0 ∧ x^2*d^2+p^2=0) ∨
  (i=6 ∧ b≠0 ∧ x^2+s^2≠0 ∧ f≠0 ∧ x^2*d+s*p=0 ∧ x^2*f+p^2=0 ∧ l = -d ∧
    q=s*f ∧ z=d*f ∧ t=p*f)

def Fast80 (O : ValuationSubring K) (co : ConstantsIn O) (η : K) (v : ResidueField O) (i : Fin 7) : Prop :=
  let a := putConstant co (m.a:ℂ)
  let ε := (X h)⁻¹
  let s := -2*v
  let p := (-2:ResidueField O)
  ∃ b d f z q t l : ResidueField O,
    Reduces O (η/ε) 0 ∧ Reduces O (ε/(k h)⁻¹^2) b ∧
    Reduces O (ε*η*((k h)⁻¹*δ^[2] (k h))) d ∧
    Reduces O (ε*η^2*((k h)⁻¹*δ^[3] (k h))) f ∧
    Reduces O (ε*η^3*((k h)⁻¹*δ^[4] (k h))) z ∧
    Reduces O (S74 h) s ∧ Reduces O (η*δ (S74 h)) p ∧
    Reduces O (η*δ (δ (W h))) p ∧ Reduces O (η^2*δ (δ (δ (W h)))) q ∧
    Reduces O (η^3*δ (δ (δ (δ (W h))))) t ∧
    2*b^2*(s*q+p^2)+8*a^2*(f+d^2)=0 ∧
    2*b^2*(s*t+3*p*q)+8*a^2*(z+3*d*f)=0 ∧
    -2*(-t-d*q+f*p+z*s)=0 ∧
    2*b^2*(p*t+q^2)+8*a^2*(d*z+f^2)=0 ∧
    4*(4*a^2*d+b^2*s*p)*(4*a^2*d*f+b^2*p*q)=(2*a*b*(s*f-q))^2 ∧
    (b = 0 → d=0 ∧ f=0 ∧ z=0 ∧ t=0) ∧
    (b ≠ 0 → 4*a^2+b^2*s^2 ≠ 0 →
      s*f=q ∧ z=d*f ∧ t=p*f ∧ (f=0 ∨ 4*a^2*d+b^2*s*p=0) ∧ (f=0 → 4*a^2*d^2+b^2*p^2=0)) ∧
    Reduces O (δ η) l ∧ q+l*p=0 ∧ (d=0 ↔ b=0) ∧ Mode80 a b s p d f z q t l i

theorem modes80 (co : ConstantsIn O) (g : Tangent69 h O η) (nx : X h ≠ 0)
    {w v : ResidueField O} (nv : v ≠ 0)
    (hw : Reduces O (W h) w) (mw : δ (W h) ∈ O)
    (vertical : Vertical71 h O η) (fast : Directions79 h O co η v) :
    ∃ i : Fin 7, Fast80 h O co η v i := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨b,d,f,z,q,t,su,hb,hd,hf,hz,hs,ds,hp,hq,ht,e1,e2,e3,e4,gram,zero,old⟩ := fast
  have dl : δ η ∈ O := by
    have t := g.log _ g.inside
    rwa [mul_comm η, mul_div_cancel_right₀ _ g.ne] at t
  obtain ⟨l,hl⟩ := (show ∃ l, Reduces O (δ η) l from ⟨_,Reduces.self (⟨_,dl⟩ : O)⟩)
  obtain ⟨_,y,dy⟩ := wrates79 h g hw mw hs ds hp hq hl
  let a := putConstant co (m.a:ℂ)
  let s := -2*v
  let p := (-2:ResidueField O)
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have np : p ≠ 0 := by unfold p; norm_num
  have ns : s ≠ 0 := mul_ne_zero np nv
  have cp : Pair74 h O η 1 p 0 := by
    simpa only [map_neg,map_ofNat] using (Pair74.cst (h:=h) (η:=η) co (-2:ℂ))
  have clock := Pair74.unique79 g dy cp
  have bundle (i : Fin 7) (iff0 : d=0 ↔ b=0) (mode : Mode80 a b s p d f z q t l i) :
      Fast80 h O co η v i :=
    ⟨b,d,f,z,q,t,l,su,hb,hd,hf,hz,hs,ds,hp,hq,ht,e1,e2,e3,e4,gram,zero,old,hl,clock,iff0,mode⟩
  by_cases nb : b = 0
  · exact ⟨3,bundle 3 ⟨fun _=>nb, fun _=>(zero nb).1⟩ (.inl ⟨rfl,nb,zero nb⟩)⟩
  have iff0 (nd : d≠0) : d=0 ↔ b=0 := iff_of_false nd nb
  by_cases n : (2*a/b)^2+s^2=0
  · obtain ⟨u,du⟩ := krates79 h co g vertical.1 nx nb hb hd hf hl
    obtain ⟨nd,rest⟩ := null80 h co g ns np u y du dy n e3 clock
    exact ⟨4, bundle 4 (iff0 nd) (.inr (.inl ⟨rfl,nb,n,rest⟩))⟩
  obtain ⟨nd,line|rot⟩ := regular80 na nb ns np e1 clock (old nb) n
  · exact ⟨5, bundle 5 (iff0 nd) (.inr (.inr (.inl ⟨rfl,nb,n,line⟩)))⟩
  · exact ⟨6, bundle 6 (iff0 nd) (.inr (.inr (.inr ⟨rfl,nb,n,rot⟩)))⟩

end QSR.Integration.Ord.AxisField.Lower
