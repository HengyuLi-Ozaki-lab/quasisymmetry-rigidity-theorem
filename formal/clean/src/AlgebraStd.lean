import EndSta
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

theorem recover {A b t : ℝ} (n : 0<A) (e : A=b*(t+2))
    (p : pol 0 A t=0) (s : slope 0 t=0) :
    t^2-3*t-2=0 ∧ 2*b=t^2 ∧ 2*A=t^2*(t+2) := by
  unfold pol at p
  unfold slope at s
  have nt : t≠0 := by intro z;rw [z] at p;linarith only [p,n]
  have q : t^2-3*t-2=0 := by apply mul_left_cancel₀ nt;linear_combination -s
  have v : 2*A=t^2*(t+2) := by linear_combination -p-t^2*q
  have a : t+2≠0 := fun g => n.ne' (by rw [e,g,mul_zero])
  exact ⟨q,by apply mul_right_cancel₀ a;linear_combination v-2*e,v⟩

section
variable {F : Type} [_root_.Field F] [CharZero F]
noncomputable def M (x t : F) := -x^2+(4-2*t)*x-t-2
noncomputable def Q (x t : F) := x^2+(2-t)*x+t+2
noncomputable def M1 (x t : F) := -2*x+4-2*t
noncomputable def Q1 (x t : F) := 2*x+2-t

theorem shape {x t A : F} (q : t^2-3*t-2=0) (a : 2*A=t^2*(t+2)) :
    pol 0 A x=(x-t)^2*M x t := by
  unfold pol M
  linear_combination (2*t*x-3*x^2)*q-a

theorem moving {x t y b T : F} (n : x-t≠0) (q : t^2-3*t-2=0) (e : 2*b=t^2)
    (j : (x-t)*(2*x*y-(x+2)*((x-t)*T))=2*b*((x-t)*T)) :
    2*x*y=Q x t*T := by
  unfold Q
  apply mul_left_cancel₀ n
  linear_combination j+(x-t)*T*(e+q)

theorem position {x t y T p A : F} (n : x-t≠0) (a : 2*A=t^2*(t+2))
    (z : T≠0) (q : t^2-3*t-2=0)
    (j : 2*x*y=Q x t*T)
    (op : denom x 0 A*(2*y)=(x-t)*T*x^2*(x^2+4*x+4-2*p)) :
    2*p*x^2= -t^2*x^2-(27*t+14) := by
  unfold Q at j
  unfold denom at op
  apply mul_left_cancel₀ (mul_ne_zero n z)
  linear_combination op-(x^3+2*x^2-2*A)*j+
    T*((x^2+(2-t)*x+t+2)*a-(t^2*(x-1)+t*(3*x-7)-x^3-2*x^2+7*x)*q)
end

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
