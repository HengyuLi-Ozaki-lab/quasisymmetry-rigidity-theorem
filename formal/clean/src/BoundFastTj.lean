import Final0as
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Normal0as
open IsLocalRing Fast
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
variable {F : Type} [_root_.Field F] [Algebra ℂ F]
variable {I : IntermediateField ℂ F} {O : ValuationSubring F} {D : Derivation ℂ F F}
variable {s x y z : F} {j : ℕ} {a b c d q : ResidueField O}

theorem boundedTwo {ι : Type} [Fintype ι] {u : ι→F} {v : ι→ResidueField O}
    (p : Clock I O s D) (mu : ∀ i, u i∈I) (ru : ∀ i, Reduces O (u i) (v i))
    (kill : ∀ {j z q}, Probe I O s D j z q → j≤2 → Reduces O (s*z) 0 → ∀ b : ι→ResidueField O,
      (∀ i, Marked I O D j z (u i) (v i) (b i)) → ∀ i, b i=0) :
    ∀ i, Bound O D 3 (u i) := by
  classical
  intro i n lt
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases n with
    | zero => exact as_member (ru i)
    | succ n =>
      by_contra out
      let r : ι→F := fun k => D^[n+1] (u k)
      let S := Finset.univ.image r
      have rs (k : ι) : r k∈S := Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩
      have nz : r i ≠ 0 := by intro e;apply out;change r i∈O;rw [e];exact O.zero_mem
      obtain ⟨z,hz,ne,dom⟩ := scale (O:=O) S ⟨_,rs i,nz⟩
      have pole : z∉O := by
        intro g
        have a := O.mul_mem _ _ (dom _ (rs i)) g
        rw [div_mul_cancel₀ _ ne] at a
        exact out a
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hz
      have mz : z∈I := hk ▸ p.iter (mu k) (n+1)
      have sm : Reduces O (s*z) 0 := by
        rw [← hk]
        unfold r
        rw [Function.iterate_succ_apply']
        exact p.still _ (p.iter (mu k) n) (ih n (by omega) k (by omega))
      obtain ⟨q,G⟩ := p.probe (n:=n) mz pole sm
      let b : ι→ResidueField O := fun j => residue O ⟨r j/z,dom _ (rs j)⟩
      have M (j : ι) : Marked I O D (n+1) z (u j) (v j) (b j) :=
        ⟨mu j,fun l lt1 => ih l lt1 j (by omega),ru j,Reduces.self (⟨r j/z,dom _ (rs j)⟩:O)⟩
      have e : Reduces O (r k/z) (b k) := (M k).top
      rw [hk,div_self ne] at e
      exact one_ne_zero (((Reduces.one O).unique e).trans (kill G (by omega) sm b M k))

end QSR.Integration.Ord.AxisField.Lower.Normal0as
