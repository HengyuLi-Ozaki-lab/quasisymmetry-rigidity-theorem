import SliceTK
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
namespace CommonTK
open FaceZ





open CommonTD
variable {F : Type} [Field F] [CharZero F] {R Z T X H : F}

def Choice (R Z T : F) : Prop :=
  R=1 ∧ ((T=0 ∧ Z^2= -1/9) ∨ (T=0 ∧ Z^2=5/583) ∨
    (T≠0 ∧ Z^2= -3711/57904 ∧ 16*T^2=29-64*Z^2))

theorem large (hp : PosIW1i R) (f : reduced R 0 (T^2)=0)
    (ex : T=0 ∨ (6*R^2+10*R)*T^2=6*R^2+14*R+9) : False := by
  unfold reduced at f
  obtain ⟨p,hp,rfl⟩ := hp
  rcases ex with rfl|eq
  · have v : 48*((p:F)+1)^2*((p:F)+4)=0 := by linear_combination f
    have j : ((48*(p+1)^2*(p+4):ℚ):F)≠0 := Rat.cast_ne_zero.mpr (by positivity)
    push_cast at j
    exact j v
  have v : 36*(2*(p:F)+1)*(2*(p:F)+3)*
      (168*(p:F)^4+780*(p:F)^3+1367*(p:F)^2+1076*(p:F)+320)=0 := by
    linear_combination -(p:F)*(3*(p:F)+5)^2*f +
      12*(402*T^2*(p:F)^4+1930*T^2*(p:F)^3+3060*T^2*(p:F)^2+1600*T^2*(p:F)-
      342*(p:F)^4-1490*(p:F)^3-2307*(p:F)^2-1476*(p:F)-320)*eq
  have j : ((36*(2*p+1)*(2*p+3)*(168*p^4+780*p^3+1367*p^2+1076*p+320):ℚ):F)≠0 :=
    Rat.cast_ne_zero.mpr (by positivity)
  push_cast at j
  exact j v

theorem restrict (hp : PosIW1i R) (f : reduced R Z (T^2)=0)
    (fr : Front R Z T X) : Choice R Z T := by
  rcases fr with ⟨rfl,_,u⟩|⟨_,rfl,u⟩
  · refine ⟨rfl,?_⟩
    unfold reduced at f
    rcases u with ⟨rfl,_⟩|⟨n,v,_⟩
    · have z : (9*Z^2+1)*(583*Z^2-5)=0 := by linear_combination -f/192
      rcases mul_eq_zero.mp z with a|a
      · exact .inl ⟨rfl,by linear_combination a/9⟩
      exact .inr (.inl ⟨rfl,by linear_combination a/583⟩)
    refine .inr (.inr ⟨n,?_,v⟩)
    linear_combination (-16*f+3*(6992*T^2-83952*Z^2-5935)*v)/(135*57904)
  exact (large hp f (u.imp And.left (fun v => v.2.1))).elim

def Trio (X H : F) : Prop :=
  (X=52/9 ∧ H= -320/27) ∨
  (X= -7796/583 ∧ H= -3842240/339889) ∨
  (X= -169/2 ∧ H= -13850455/28952)

theorem trio (ch : Choice R Z T) (cs : Cases R Z T X H) : Trio X H := by
  have nz : Z≠0 := by
    intro z
    rcases ch with ⟨_,⟨_,v⟩|⟨_,v⟩|⟨_,v,_⟩⟩ <;> rw [z] at v <;> norm_num at v
  obtain ⟨_,_,data⟩ := cs.resolve_right (fun v => nz v.2.1)
  rcases ch with ⟨_,⟨z,v⟩|⟨z,v⟩|⟨n,v,_⟩⟩
  · obtain ⟨_,u,h⟩ := data.resolve_right (fun v => v.1 z)
    left
    rw [u,h,show Z^4=(Z^2)^2 by ring,v]
    norm_num
  · obtain ⟨_,u,h⟩ := data.resolve_right (fun v => v.1 z)
    right;left
    rw [u,h,show Z^4=(Z^2)^2 by ring,v]
    norm_num
  obtain ⟨_,_,u,h⟩ := data.resolve_left (fun v => n v.1)
  rw [v] at h
  exact .inr (.inr ⟨by linear_combination u/2,by linear_combination h/4⟩)

theorem pull (φ : ℝ →+* F) {x y : ℝ} (v : Trio (φ x) (φ y)) : Trio x y := by
  unfold Trio at *
  rcases v with ⟨u,w⟩|⟨u,w⟩|⟨u,w⟩
  · left
    constructor <;> apply φ.injective <;> simp only [map_div₀,map_neg,map_ofNat] <;> assumption
  · right;left
    constructor <;> apply φ.injective <;> simp only [map_div₀,map_neg,map_ofNat] <;> assumption
  right;right
  constructor <;> apply φ.injective <;> simp only [map_div₀,map_neg,map_ofNat] <;> assumption

end CommonTK
end QSR.Integration.Ord.AxisField.Lower
