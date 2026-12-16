import VanishTQ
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {χ t : ℂ} {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

open CommonTF (coeff frame_x)
open Taylor0av (track prod sc power)
variable {v u0 l τ : ℕ→ResidueField O}

variable {y : K}

theorem tracked (c : Clock (intrinsic h) O s (deriv s))
    (de : Reduces O (δ s) 1)
    (g : Taylor0av.Jet O (deriv s) (δ s) v) (u : Taylor0av.Jet O (deriv s) (s*y) l)
    (mx : y∈intrinsic h) (n : ℕ) :
    (s^(n+1)*δ^[n] y)∈intrinsic h ∧
    Taylor0av.Jet O (deriv s) (s^(n+1)*δ^[n] y) (track v 1 l n) := by
  have m (n : ℕ) : δ^[n] y∈intrinsic h := by
    induction n with
    | zero => exact mx
    | succ n ih => rw [Function.iterate_succ_apply'];exact intrinsic_stable h _ ih
  refine ⟨mul_mem (pow_mem c.ms _) (m n),?_⟩
  induction n with
  | zero => rw [pow_one,Function.iterate_zero_apply];exact u
  | succ n ih =>
    rw [Function.iterate_succ_apply',Scale0at.next_eq (de.nonzero one_ne_zero)]
    exact g.mul ((ih.euler c (mul_mem (pow_mem c.ms _) (m n))).sub
      ((Taylor0av.natural c.co _).mul ih))

noncomputable def table {F : Type} [Field F] (L v u x t : ℕ→F) (i : ℕ) : ℕ→F :=
  if i=0 then Taylor0av.shift else if i=1 then u else if i≤16 then sc (L i) else
  if i=17 then sc 1 else if i≤23 then track v 1 x (i-18) else
    track v 1 t (min (i-24) 5)

structure Taylor (h : Ready u m) (O : ValuationSubring K)
    (v u0 l τ : ℕ→ResidueField O) : Prop where
  Vval : Taylor0av.Jet O (deriv (eps h)) (δ (eps h)) v
  Uval : Taylor0av.Jet O (deriv (eps h)) (eps h^2*k h^2) u0
  Xval : Taylor0av.Jet O (deriv (eps h)) (eps h*X h) l
  Tval : Taylor0av.Jet O (deriv (eps h)) (eps h*torque h) τ

theorem choose (g : Scene h r O χ t) (rows : FieldRows h r) :
    ∃ v u0 l τ, Taylor h O v u0 l τ := by
  obtain ⟨a,b,c,d⟩ := regular4 g rows
  obtain ⟨_,a⟩ := Taylor0av.pick g.co a
  obtain ⟨_,b⟩ := Taylor0av.pick g.co b
  obtain ⟨_,c⟩ := Taylor0av.pick g.co c
  obtain ⟨_,d⟩ := Taylor0av.pick g.co d
  exact ⟨_,_,_,_,a,b,c,d⟩

noncomputable def labels (co : ConstantsIn O) (m : Mark Ω B Ψ) (r : Remaining) (i : ℕ) :=
  putConstant co (coeff m r i)

theorem Taylor.grid (a : Taylor h O v u0 l τ) (g : Scene h r O χ t) (i : ℕ) :
    inputs h r (eps h) i∈intrinsic h ∧
      Taylor0av.Jet O (deriv (eps h)) (inputs h r (eps h) i)
        (table (labels g.co m r) v u0 l τ i) := by
  have c := speed g.clock
  by_cases p : 2 ≤ i ∧ i ≤ 16
  · have eq : inputs h r (eps h) i=turn (coeff m r i) := by
      obtain ⟨lo,hi⟩ := p
      have q : (ord i).x=0 := by interval_cases i <;> rfl
      unfold inputs pt
      rw [q,pow_zero,one_mul]
      interval_cases i <;> rfl
    rw [eq,table,if_neg (by omega),if_neg (by omega),if_pos p.2]
    exact ⟨(intrinsic h).algebraMap_mem _,Taylor0av.constant g.co _⟩
  have tx := tracked c g.clock.de a.Vval a.Xval (frame_x h)
  have tv := tracked c g.clock.de a.Vval a.Tval (torsion_mem h)
  by_cases q : i≤28
  · interval_cases i <;> try omega
    · have ini : inputs h r (eps h) 0=eps h := by
        change (eps h)^1*↑(1:ℕ)=eps h
        rw [pow_one,Nat.cast_one,mul_one]
      rw [ini]
      exact ⟨c.ms,Taylor0av.time c⟩
    · exact ⟨mul_mem (pow_mem c.ms 2) (pow_mem (show k h∈intrinsic h from (intrinsic_jets h 0).1) 2),a.Uval⟩
    · have ini : inputs h r (eps h) 17=1 := by
        change (eps h)^1*W h=1
        rw [pow_one,g.part]
      rw [ini]
      exact ⟨one_mem _,Taylor0av.one c.co⟩
    · exact tx 0
    · exact tx 1
    · exact tx 2
    · exact tx 3
    · exact tx 4
    · exact tx 5
    · exact tv 0
    · exact tv 1
    · exact tv 2
    · exact tv 3
    · exact tv 4

  have ini : inputs h r (eps h) i=inputs h r (eps h) 29 := by
    have p : src i=src 29 := by unfold src;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    have e : ord i=ord 29 := by unfold ord;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    unfold inputs pt
    rw [p,e]
  rw [ini,table,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),min_eq_right (by omega)]
  exact tv 5

end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
