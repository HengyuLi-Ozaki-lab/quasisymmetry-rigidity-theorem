import PosW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Normal0as
open IsLocalRing
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
variable {F : Type} [_root_.Field F] [Algebra ℂ F]
variable {I : IntermediateField ℂ F} {O : ValuationSubring F} {D : Derivation ℂ F F}
variable {s x y z : F} {j : ℕ} {a b c d q : ResidueField O}

structure Clock (I : IntermediateField ℂ F) (O : ValuationSubring F)
    (s : F) (D : Derivation ℂ F F) : Prop where
  co : ConstantsIn O
  ms : s∈I
  ts : Reduces O s 0
  ds : D s=1
  closed : ∀ x∈I, D x∈I
  still : ∀ x∈I, x∈O → Reduces O (s*D x) 0
  log : ∀ x∈I, s*D x/x∈O
  strict : ∀ x∈I, x≠0 → Reduces O x 0 → ∀ t, Reduces O (s*D x/x) t → PosIW1i t

def Bound (O : ValuationSubring F) (D : Derivation ℂ F F) (j : ℕ) (x : F) : Prop :=
  ∀ n<j, D^[n] x∈O

def Regular (O : ValuationSubring F) (D : Derivation ℂ F F) (x : F) : Prop :=
  ∀ n : ℕ, D^[n] x∈O

structure Marked (I : IntermediateField ℂ F) (O : ValuationSubring F) (D : Derivation ℂ F F)
    (j : ℕ) (z x : F) (a b : ResidueField O) : Prop where
  mx : x∈I
  reg : Bound O D j x
  rx : Reduces O x a
  top : Reduces O (D^[j] x/z) b

structure Probe (I : IntermediateField ℂ F) (O : ValuationSubring F) (s : F)
    (D : Derivation ℂ F F) (j : ℕ) (z : F) (q : ResidueField O) : Prop
    extends Clock I O s D where
  pos : 0<j
  mz : z∈I
  pole : z∉O
  rate : Reduces O (s*D z/z) (q-j)
  good : PosIW1i q
  gap : ∀ n : ℕ, q ≠ (n : ResidueField O)

theorem Clock.iter (p : Clock I O s D) (mx : x∈I) (j : ℕ) : D^[j] x∈I := by
  induction j with
  | zero => exact mx
  | succ j ih => rw [Function.iterate_succ_apply']; exact p.closed _ ih

theorem Probe.nz (p : Probe I O s D j z q) : z≠0 := by
  intro h
  exact p.pole (h.symm ▸ O.zero_mem)

theorem Probe.small (p : Probe I O s D j z q) (mx : x∈O) : Reduces O (x/z) 0 := by
  obtain ⟨e,eq,_,v⟩ := pole_inverse p.pole
  have t : Reduces O z⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left eq,v⟩
  rw [div_eq_mul_inv]
  simpa only [mul_zero] using (Reduces.self (⟨x,mx⟩:O)).mul t

end QSR.Integration.Ord.AxisField.Lower.Normal0as
