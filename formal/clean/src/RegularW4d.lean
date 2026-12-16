import ColumnsW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {r t x z p U V T H μ ν : K}

structure Regular (r t x z p U V T H μ ν : K) : Prop where
  prodM : p*x = t*μ
  prodN : p*z = t*ν
  diffM : D r μ+(Xcoef x z p+D r t/t)*μ = T*x+p*U
  diffN : D r ν+μ+(Zcoef x z p+D r t/t)*ν = T*z+p*V
  row : first z*μ + second z p*ν = H
  row' : left r x z p*μ+right r x z p*ν = head r t H (T*x+p*U) (T*z+p*V) z p

theorem Field.regular (h : Field r t x z p U V T H) (nt : t ≠ 0)
    (nd : det r x z p ≠ 0) :
    let J := head r t H (T*x+p*U) (T*z+p*V) z p
    Regular r t x z p U V T H (coordM r x z p H J) (coordN r x z p H J) := by
  intro J
  let μ := coordM r x z p H J
  let ν := coordN r x z p H J
  change Regular r t x z p U V T H μ ν
  obtain ⟨m,n⟩ : p*x = t*μ ∧ p*z = t*ν := h.solve nt nd
  obtain ⟨b,c⟩ := h.products
  rw [m,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at b
  rw [m,n,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at c
  have e : D r t = t*(D r t/t) := (mul_div_cancel₀ _ nt).symm
  have f : first z*(p*x)+second z p*(p*z)=t*H := h.obs
  have g : left r x z p*(p*x)+right r x z p*(p*z)=t*J := h.next nt
  rw [m,n] at f g
  refine ⟨m,n,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ nt
    linear_combination b-μ*e
  · apply mul_left_cancel₀ nt
    linear_combination c-ν*e
  · apply mul_left_cancel₀ nt
    linear_combination f
  · change _ = J
    apply mul_left_cancel₀ nt
    linear_combination g

noncomputable def advance (r t x z p U V T s : K) (q : K × K × K) : K × K × K :=
  (D r q.1+(s-Xcoef x z p)*q.1-q.2.1,
   D r q.2.1+(s-Zcoef x z p)*q.2.1,
   D r q.2.2+(D r t/t+s)*q.2.2-q.1*(T*x+p*U)-q.2.1*(T*z+p*V))

noncomputable def row (z p H : K) : K × K × K := (first z,second z p,H)

noncomputable def solves (μ ν : K) (q : K × K × K) : Prop := q.1*μ+q.2.1*ν=q.2.2

theorem Regular.step (h : Regular r t x z p U V T H μ ν)
    (s : K) (q : K × K × K) (b : solves μ ν q) :
    solves μ ν (advance r t x z p U V T s q) := by
  unfold solves at b
  have d := congrArg (D r) b
  rw [map_add,Derivation.leibniz,Derivation.leibniz (D r) q.2.1 ν] at d
  simp only [smul_eq_mul] at d
  simp only [solves,advance]
  linear_combination d+(D r t/t+s)*b-q.1*h.diffM-q.2.1*h.diffN

theorem Regular.iterate (h : Regular r t x z p U V T H μ ν) (s : K) (n : ℕ) :
    solves μ ν ((advance r t x z p U V T s)^[n] (Drift4d.row z p H)) := by
  induction n with
  | zero => exact h.row
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.step s _ ih

noncomputable def Q (r t x z p U V T H e s : K) : K × K × K :=
  let a := row z p H
  let b := advance r t x z p U V T s a
  let c := advance r t x z p U V T s b
  (4*e+1) • c - (12*e*(3*e+1)) • b + (e*(64*e^2+18*e-1)) • a

theorem Regular.Q (h : Regular r t x z p U V T H μ ν) (e s : K) :
    solves μ ν (Drift4d.Q r t x z p U V T H e s) := by
  let a := Drift4d.row z p H
  let b := advance r t x z p U V T s a
  let c := advance r t x z p U V T s b
  have ha : solves μ ν a := h.row
  have hb : solves μ ν b := h.step s _ ha
  have hc : solves μ ν c := h.step s _ hb
  unfold solves at *
  change ((4*e+1)*c.1-12*e*(3*e+1)*b.1+e*(64*e^2+18*e-1)*a.1)*μ+
    ((4*e+1)*c.2.1-12*e*(3*e+1)*b.2.1+e*(64*e^2+18*e-1)*a.2.1)*ν=
    (4*e+1)*c.2.2-12*e*(3*e+1)*b.2.2+e*(64*e^2+18*e-1)*a.2.2
  linear_combination (4*e+1)*hc-12*e*(3*e+1)*hb+e*(64*e^2+18*e-1)*ha

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

