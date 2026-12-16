import MatrixW2e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]

noncomputable def singularW2e : Prop :=
  ∀ (n : ℕ) (col shift : Fin n → MonW2e) (rows : Fin n → ZRowW2e),
    testW2e col shift rows → (squareW2e col shift rows).det = 0

theorem singular_specW2e (h : singularW2e) {n : ℕ} {col shift : Fin n → MonW2e}
    {rows : Fin n → ZRowW2e} (fit : testW2e col shift rows)
    {R : Type} [CommRing R] (φ : Polynomial ℤ →+* R) :
    (φ.mapMatrix (squareW2e col shift rows)).det = 0 := by
  rw [← φ.map_det,h n col shift rows fit,map_zero]

theorem determinantW2e [Algebra ℂ F] {r : F} (tr : Transcendental ℂ r)
    (k : excisedW2e r) : singularW2e := by
  obtain ⟨v,ker,d₀,d₁,d₂,d₃,non⟩ := k
  have del : ∀ x, holeW2e x → v x=0 := by
    intro x h
    rcases h with rfl|rfl|rfl|rfl
    · exact d₀
    · exact d₁
    · exact d₂
    · exact d₃
  intro n col shift rows test
  obtain ⟨inj,⟨j,hj⟩,valid⟩ := test
  let φ : Polynomial ℤ →+* F := (Polynomial.aeval r).toRingHom
  have tr' : Transcendental ℤ r := tr.restrictScalars (by
    intro i j h
    simpa using h)
  have hi : Function.Injective φ := transcendental_iff_injective.mp tr'
  have idX : φ Polynomial.X = r := Polynomial.aeval_X r
  have ky : kernelW2e (φ Polynomial.X) v := idX.symm ▸ ker
  apply hi
  rw [φ.map_det,map_zero]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun i => v (col i),?_,?_⟩
  · intro bad
    have hj' : v (col j) = 0 := congrFun bad j
    exact non (hj ▸ hj')
  · ext i
    change (∑ a, φ (collectW2e (shift i) (col a) (rows i))*v (col a)) = 0
    rw [sumW2e φ v del col inj _ _ (valid i).2]
    exact rowW2e φ ky (valid i).1

end QSR.Integration.Ord.AxisField.Lower

