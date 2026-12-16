import TermsW0h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 70000000
set_option maxRecDepth 74000

theorem deriv0h (x w v z m L H d S : K) (ns : S ≠ 0)
    (dx : δ x=S*v) (dv : δ v=S*z) (dw : δ w=S*(H-2*(x+L)-w^2))
    (dm : δ m=0) (dl : δ L=0) (dh : δ H=0) (dd : δ d=0)
    (eq : x*((x+L)^2+w^2+d)=m) :
    let T := x+L
    let t := H-2*T-w^2
    let y := 2*T*x^2+m
    y*v+2*w*t*x^2=0 ∧ y*z+(2*x^2+4*T*x)*v^2+(-4*w*x^2+4*w*x*t)*v+
        (2*(x*t)^2-4*w^2*t*x^2)=0 := by
  intro T t y
  have b := congrArg δ eq
  simp only [Derivation.leibniz,Derivation.leibniz_pow,map_add,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,dd,dm,dx,dw,dl] at b
  have one : y*v+2*w*t*x^2=0 := by
    apply mul_left_cancel₀ ns
    rw [mul_zero]
    dsimp only [y,t,T]
    rw [←eq]
    linear_combination x*b
  refine ⟨one,?_⟩
  have two := congrArg δ one
  dsimp only [y,t,T] at two ⊢
  have d2 : δ (2:K) = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  simp only [Derivation.leibniz,Derivation.leibniz_pow,map_add,map_sub,smul_eq_mul,nsmul_eq_mul,
    Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,dd,dm,dx,dw,dl,d2,dv,dh,map_zero] at two
  apply mul_left_cancel₀ ns
  rw [mul_zero]
  linear_combination two

theorem eliminateZ0h (x T w v z m t : K)
    (q : (2*T*x^2+m)*v+2*w*t*x^2=0)
    (s : (2*T*x^2+m)*z+(2*x^2+4*T*x)*v^2+(-4*w*x^2+4*w*x*t)*v+
        (2*(x*t)^2-4*w^2*t*x^2)=0) :
    let y := 2*T*x^2+m
    let j := x*w^2
    let h := x*t
    y^3*z = -2*h^2*y^2+4*j*h*(y-2*x^2)*y+4*j*h^2*(2*m-2*x^3) := by
  dsimp only
  linear_combination (2*T*x^2+m)^2*s -
    ((2*x^2+4*T*x)*((2*T*x^2+m)*v-2*w*t*x^2)+(-4*w*x^2+4*w*x*t)*(2*T*x^2+m))*q

theorem compose0h (x w v z m L H d u e b c S : K) (ns : S ≠ 0)
    (dx : δ x=S*v) (dv : δ v=S*z) (dw : δ w=S*(H-2*(x+L)-w^2))
    (dm : δ m=0) (dl : δ L=0) (dh : δ H=0) (dd : δ d=0)
    (eq : x*((x+L)^2+w^2+d)=m)
    (row : let T := x+L
           16*T*z+16*v^2+(40*T-24)*w*v+(-8*T^2+32*T+u)*w^2+
             (-24*T^3+e*T^2+b*T+c)=0) :
    raw0h x m L H d u e b c=0 := by
  let T := x+L
  let t := H-2*T-w^2
  let y := 2*T*x^2+m
  obtain ⟨q,s⟩ := deriv0h x w v z m L H d S ns dx dv dw dm dl dh dd eq
  have a := eliminateZ0h x T w v z m t q s
  have j : m-x*(T^2+d)=x*w^2 := by dsimp only [T];linear_combination -eq
  have h : (H-2*T)*x-x*w^2=x*t := by dsimp only [t];ring
  unfold raw0h
  dsimp only
  rw [j,h]
  change y*v+2*w*t*x^2=0 at q
  change 16*T*z+16*v^2+(40*T-24)*w*v+(-8*T^2+32*T+u)*w^2+
    (-24*T^3+e*T^2+b*T+c)=0 at row
  linear_combination (norm := ring1!) x*y^3*row - 16*T*x*a -
    (16*x*y*(y*v-2*w*t*x^2)+(40*T-24)*x*w*y^2)*q

end QSR.Integration.Ord.AxisField.Lower
