import Forms65
import Taylor65
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

noncomputable def zlit65 (z : ℤ) : Pack.Data :=
  ⟨true,0,0,1,Raw.cons 0 z .nil⟩

noncomputable def Form65.code : Form65 → Pack.Data :=
  @Form65.rec (fun _ => Pack.Data) zlit65 Data.atom
    (fun _ _ x y => x.plus y) (fun _ _ x y => x.mul y)

structure Dual65 where
  c : Pack.Data
  d : Pack.Data

namespace Dual65

noncomputable def integer (z : ℤ) : Dual65 := ⟨zlit65 z, zlit65 0⟩
noncomputable def plus (x y : Dual65) : Dual65 := ⟨x.c.plus y.c, x.d.plus y.d⟩
noncomputable def mul (x y : Dual65) : Dual65 :=
  ⟨x.c.mul y.c,(x.d.mul y.c).plus (x.c.mul y.d)⟩
noncomputable def power (x : Dual65) : ℕ → Dual65 :=
  @Nat.rec (fun _ => Dual65) (integer 1) (fun _ a => x.mul a)
noncomputable def slot (i : ℕ) : Dual65 :=
  ⟨(pointForm65 i).code,(speedForm65 i).code⟩
noncomputable def epsilon : Dual65 := ⟨zlit65 0,epsForm65.code⟩

end Dual65

variable {F : Type} [Field F] {O : ValuationSubring F}
  {x y t : F} {ρ : ℕ → F} {a b : Dual65}

theorem zlit65_spec (ρ : ℕ → F) (z : ℤ) : Correct ρ (z:F) (zlit65 z) := by
  intro _
  refine ⟨one_ne_zero,?_,?_⟩
  · change Raw.cap 0 (Raw.cons 0 z .nil)
    unfold Raw.cons
    split
    · trivial
    · exact ⟨good_zero,trivial⟩
  · change Raw.meaning ρ (Raw.cons 0 z .nil) = (z:F) * ((1:ℕ):F) * basis ρ ^ 0
    rw [Raw.cons_spec,value_zero]
    change (z:F)*1 + 0 = _
    simp

theorem Form65.code_spec (ρ : ℕ → F) (f : Form65) : Correct ρ (f.eval ρ) f.code := by
  induction f with
  | lit z => exact zlit65_spec _ _
  | atom i => exact Correct.atom _ _
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.mul b

def Tracks65 (O : ValuationSubring F) (t : F) (ρ : ℕ → F) (x : F) (a : Dual65) : Prop :=
  ∃ c d : F, Taylor65 O t x c d ∧ Correct ρ c a.c ∧ Correct ρ d a.d

namespace Tracks65

theorem integer (O : ValuationSubring F) (t : F) (ρ : ℕ → F) (z : ℤ) :
    Tracks65 O t ρ (z:F) (.integer z) := by
  refine ⟨_,_,Taylor65.int O t z,zlit65_spec _ _,?_⟩
  simpa only [Int.cast_zero] using zlit65_spec ρ 0

theorem add (u : Tracks65 O t ρ x a) (v : Tracks65 O t ρ y b) :
    Tracks65 O t ρ (x+y) (a.plus b) := by
  obtain ⟨_,_,p,pc,pd⟩ := u
  obtain ⟨_,_,q,qc,qd⟩ := v
  exact ⟨_,_,p.add q,pc.plus qc,pd.plus qd⟩

theorem mul (u : Tracks65 O t ρ x a) (v : Tracks65 O t ρ y b) (st : Reduces O t 0) :
    Tracks65 O t ρ (x*y) (a.mul b) := by
  obtain ⟨_,_,p,pc,pd⟩ := u
  obtain ⟨_,_,q,qc,qd⟩ := v
  exact ⟨_,_,p.mul q st,pc.mul qc,(pd.mul qc).plus (pc.mul qd)⟩

theorem pow (u : Tracks65 O t ρ x a) (st : Reduces O t 0) (n : ℕ) :
    Tracks65 O t ρ (x^n) (a.power n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    simpa only [Int.cast_one] using integer O t ρ 1
  | succ n ih =>
    rw [pow_succ']
    exact u.mul ih st

theorem low (u : Taylor65 O t x 0 0) (ρ : ℕ → F) :
    Tracks65 O t ρ x (.integer 0) := by
  have z : Correct ρ 0 (zlit65 0) := by simpa using zlit65_spec ρ 0
  exact ⟨0,0,u,z,z⟩

end Tracks65

theorem Taylor65.mem {c d : F} (h : Taylor65 O t x c d) (st : Reduces O t 0) :
    x ∈ O := by
  obtain ⟨u,hu,eq,_⟩ := h.term
  rw [eq]
  exact O.toSubring.add_mem h.base (O.toSubring.mul_mem (as_member st) hu)

end QSR.Integration.Ord.AxisField.Fast
