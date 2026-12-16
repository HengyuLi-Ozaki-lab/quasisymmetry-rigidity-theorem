import GlobalStd
import AlgebraStd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat

variable {r : Remaining} {x t T : K}

theorem realD (a : ℝ) : δ (realInclusion a)=0 := Derivation.map_algebraMap δ (a:ℂ)

structure Conic (h : Ready u m) (x t T : K) : Prop where
  eqx : x=point h
  nx : x≠0
  tx : Transcendental ℂ x
  ct : ∃ b : ℝ, t=realInclusion b
  qt : t^2-3*t-2=0
  atn : 2*normA h=t^2*(t+2)
  eu : sqU h=x^2
  ey : valY h=(x-t)*T
  et : T^2=q68 h/2*M x t
  nt : T≠0
  dx : 2*x*δ x=Q x t*T
  dp : 2*drive h*x^2= -t^2*x^2-(27*t+14)

theorem conic (rows : FieldRows h r) (ends : EndsW0j h) (pole : AllStrong h)
    (f : MildAt h) (tk : Transcendental ℂ (k h)) (ty : Transcendental ℂ (mass h)) :
    ∃ t T, Conic h (point h) t T := by
  obtain ⟨b,t,eq,sc,idn,p,s⟩ := params rows ends pole f tk
  obtain ⟨q,e,v⟩ := recover (pos m) sc p s
  have qt := congrArg realInclusion q
  have eb := congrArg realInclusion e
  have av := congrArg realInclusion v
  simp only [map_zero,map_ofNat,map_sub,map_add,map_mul,map_pow] at qt eb av
  have tx := pointTrans eq tk
  have nx : point h≠0 := by
    have z := (finite_fibre tx 0).1
    rwa [map_zero,sub_zero] at z
  let B := realInclusion t
  have n : point h-B≠0 := (finite_fibre tx (t:ℂ)).1
  let T := valY h/(point h-B)
  have ey : valY h=(point h-B)*T := (mul_div_cancel₀ _ n).symm
  have nt : T≠0 := by
    intro bad
    obtain ⟨O,co,out⟩ := place_over_field ℂ ty
    rw [bad,mul_zero,valY,div_eq_zero_iff] at ey
    have z := (mul_eq_zero.mp (ey.resolve_right (nz h))).resolve_left (by norm_num)
    exact out (by rw [z];exact O.zero_mem)
  have et : T^2=q68 h/2*M (point h) B := by
    apply mul_left_cancel₀ (pow_ne_zero 2 n)
    rw [←mul_pow,←ey,curve eq,map_zero,shape qt av]
    ring
  have od := ode h eq (realD 0)
  rw [eq,map_zero,add_zero,ey] at od
  have eu := eq
  rw [map_zero,add_zero] at eu
  rw [rate,eu,dsq,ey] at idn
  have dx := moving n qt eb idn
  rw [←norm_eq] at av
  exact ⟨B,T,rfl,nx,tx,⟨t,rfl⟩,qt,av,eu,ey,et,nt,dx,position n av nt qt dx od⟩

theorem Conic.dt (g : Conic h x t T) : δ t=0 := by
  obtain ⟨b,rfl⟩ := g.ct
  exact realD b

theorem Conic.dT (g : Conic h x t T) :
    8*x*δ T=q68 h*M1 x t*Q x t := by
  have y := congrArg δ g.et
  have t0 : δ (q68 h/2)=0 := by
    rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,twoD,qzero,smul_zero,
      smul_zero,smul_zero,add_zero]
  simp only [dsq,Derivation.leibniz,smul_eq_mul,t0,M,map_sub,map_add,map_neg,twoD,
    d₂ 4,g.dt,mul_zero,add_zero,sub_zero] at y
  apply mul_left_cancel₀ g.nt
  unfold M1
  linear_combination 4*x*y+q68 h*(-2*x+4-2*t)*g.dx

theorem Conic.k2 (g : Conic h x t T) : U₀ h=q68 h*x^2/2 := by
  have p := g.eu
  rw [sqU,div_eq_iff (nz h)] at p
  linear_combination p/2

theorem Conic.Xeq (g : Conic h x t T) : x^2*X h=Q x t*T/2 := by
  have y := congrArg δ g.k2
  rw [du,g.k2] at y
  have v : δ (q68 h*x^2/2)=q68 h*x*δ x := by
    rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,Derivation.leibniz,
      dsq,qzero,twoD]
    simp only [smul_eq_mul]
    ring
  rw [v] at y
  apply mul_left_cancel₀ (nz h)
  linear_combination y+q68 h*g.dx/2

theorem Conic.we (g : Conic h x t T) : x^2*W h=(x-t)*T :=
  by rw [←g.eu,←relY,g.ey]

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
