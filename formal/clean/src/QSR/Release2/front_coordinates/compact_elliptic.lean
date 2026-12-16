import QSR.Release2.front_coordinates.physical_crossing
import QSR.Release2.ma.t2_interface_laplacian

noncomputable section
namespace QSR.FrontBox
open QSR.Target QSR.LocalJet QSR.Rotation QSR.RotationVariation QSR.TokamakInterfaceLaplacian
open T1SecondOrderNorms Set Filter Matrix
open scoped ContDiff Topology

def firstMass (U : Field) (δ : Scalar) (x : V) :=
  (∑ i,(coordinateSquare 0 (fun z => U z i) x+coordinateSquare 1 (fun z => U z i) x)) +
  coordinateSquare 0 δ x + coordinateSquare 1 δ x

private theorem firstMass_nonnegative (U : Field) (δ : Scalar) (x : V) : 0≤firstMass U δ x := by
  have g (f : Scalar) : 0≤coordinateSquare 1 f x := by
    change 0≤∑ i,grad f x i*grad f x i
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact add_nonneg (add_nonneg (Finset.sum_nonneg (fun i _ => add_nonneg (sq_nonneg _) (g _))) (sq_nonneg _)) (g _)

theorem compact_regular_elliptic {Ω K₀ : Set V} {B u : Field} {p ψ : Scalar}
    (dom : Domain Ω) (eq : Equilibrium Ω B p) (qs : StrongQS Ω B p ψ u)
    (ck : IsCompact K₀) (inside : K₀⊆Ω) (reg : ∀ x∈K₀,grad ψ x≠0) :
    ∃ (O : Set V) (C : ℝ), IsOpen O ∧ K₀⊆O ∧ O⊆Ω ∧ 0<C ∧ ∀ x∈O,∀ a o : V,
      let U := corrected (K a o) B p
      ∀ i : Fin 3,(tokamakLaplacian (fun z => U z i) x)^2≤C*firstMass U (act (K a o) ψ) x := by
  classical
  choose W d op loc sub dp est using fun x : K₀ => regular_laplacian_coordinate_bound dom eq qs (inside x.2) (reg x x.2)
  obtain ⟨I,cover⟩ := ck.elim_finite_subcover W op (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,loc _⟩)
  let C := 1+∑ j∈I,d j
  have sumpos : 0≤∑ j∈I,d j := Finset.sum_nonneg fun _ _ => (dp _).le
  refine ⟨⋃ j∈I,W j,C,isOpen_biUnion (fun j _ => op j),cover,?_,by dsimp [C]; linarith,?_⟩
  · exact iUnion₂_subset fun j _ => sub j
  · intro x hx a o U i
    obtain ⟨j,h⟩ := mem_iUnion.mp hx
    obtain ⟨hj,inW⟩ := mem_iUnion.mp h
    have small := Finset.single_le_sum (s:=I) (f:=d) (fun j _ => (dp j).le) hj
    exact (est j x inW a o i).trans (mul_le_mul_of_nonneg_right (show d j≤C by dsimp [C]; linarith)
      (firstMass_nonnegative U (act (K a o) ψ) x))

#print axioms compact_regular_elliptic
end QSR.FrontBox
