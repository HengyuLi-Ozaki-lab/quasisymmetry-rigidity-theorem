import FinalW4e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {x y z r a b s : K}

structure Steady (O : ValuationSubring K) (M : IntermediateField ℂ K) (r x : K) : Prop where
  mem : x ∈ M
  val : x ∈ O
  der : Reduces O (D r x) 0

theorem Steady.const (co : ConstantsIn O) (u : ℂ) :
    Steady O M r (algebraMap ℂ K u) :=
  ⟨M.algebraMap_mem _,co _,by rw [Derivation.map_algebraMap]; exact Reduces.zero O⟩

theorem Steady.add (h : Steady O M r x) (k : Steady O M r y) : Steady O M r (x+y) := by
  refine ⟨add_mem h.mem k.mem,O.add_mem _ _ h.val k.val,?_⟩
  rw [map_add]
  simpa only [zero_add] using h.der.add k.der

theorem Steady.mul (h : Steady O M r x) (k : Steady O M r y) : Steady O M r (x*y) := by
  refine ⟨mul_mem h.mem k.mem,O.mul_mem _ _ h.val k.val,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  simpa only [mul_zero,zero_add] using
    ((Reduces.self (⟨_,h.val⟩ : O)).mul k.der).add ((Reduces.self (⟨_,k.val⟩ : O)).mul h.der)

noncomputable def Phase (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r s : K) (n : ℤ) (x : K) := x ∈ M ∧ x/s ∈ O ∧ Tiny134 O s (D r x-(n:K)*x)

variable {n : ℤ}

theorem Steady.phase (h : Steady O M r x) (co : ConstantsIn O)
    (ma : a ∈ M) (va : a/s ∈ O) (mode : ModeW4b O r n a) :
    Phase O M r s n (a*x) := by
  have eq : Reduces O (D r a/a) (n:ResidueField O) := mode.1
  have err := ((eq.sub (coef136 co n)).mul (Reduces.self (⟨_,h.val⟩ : O))).add h.der
  rw [sub_self,zero_mul,zero_add] at err
  have te : Tiny134 O a (D r (a*x)-(n:K)*(a*x)) := by
    unfold Tiny134
    convert err using 1
    change _ = (D r a/a-(n:K))*x+D r x
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp [mode.2]
    ring
  refine ⟨mul_mem ma h.mem,?_,shift141 mode.2 va te⟩
  rw [mul_div_right_comm]
  exact O.mul_mem _ _ va h.val

theorem Phase.plus (h : Phase O M r s n x) (k : Phase O M r s n y) :
    Phase O M r s n (x+y) := by
  refine ⟨add_mem h.1 k.1,by rw [add_div];exact O.add_mem _ _ h.2.1 k.2.1,?_⟩
  convert h.2.2.add k.2.2 using 1
  rw [map_add]
  ring

theorem isolate (clock : Transport4c.Clock O M r)
    (h : Phase O M r s 0 x) (k : Phase O M r s (-1) y) (l : Phase O M r s 1 z)
    (e : Tiny134 O s (x+y+z)) :
    Tiny134 O s x ∧ Tiny134 O s y ∧ Tiny134 O s z := by
  have f {t : K} (m : t ∈ M) (v : Tiny134 O s t) : Tiny134 O s (D r t) :=
    clock.small _ m _ v
  have e₁ := f (add_mem (add_mem h.1 k.1) l.1) e
  rw [map_add,map_add] at e₁
  have e₂ : Tiny134 O s (z-y) := by
    convert e₁.sub ((h.2.2.add k.2.2).add l.2.2) using 1
    push_cast
    ring
  have e₃ := f (sub_mem l.1 k.1) e₂
  rw [map_sub] at e₃
  have e₄ : Tiny134 O s (z+y) := by
    convert e₃.sub (l.2.2.sub k.2.2) using 1
    push_cast
    ring
  refine ⟨?_,?_,?_⟩
  · convert e.sub e₄ using 1
    ring
  · apply Tiny134.unit138 clock.co 2 (by decide)
    convert e₄.sub e₂ using 1
    push_cast
    ring
  · apply Tiny134.unit138 clock.co 2 (by decide)
    convert e₄.add e₂ using 1
    push_cast
    ring

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

