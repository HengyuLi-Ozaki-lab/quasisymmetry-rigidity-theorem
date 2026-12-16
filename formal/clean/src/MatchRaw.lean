import Symbol
/-! Third-layer coefficients use first derivatives of the positions through
degree two only. Hence the free fourth-derivative vector drops out identically. -/
noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
open scoped ContDiff

theorem formalD_free {F : Jet → ℝ} (hF : ∀ x : Jet, F x = F (x.1,0))
    (z : Pair) (x : Jet) : formalD z F x = formalD 0 F x := by
  unfold formalD
  by_cases d : DifferentiableAt ℝ F x
  · let L := ContinuousLinearMap.inr ℝ Low Pair
    have a := d.hasFDerivAt
    have b : HasFDerivAt (fun t => x + L t) L (0:Pair) := L.hasFDerivAt.const_add _
    have e : x + L 0 = x := by simp
    rw [← e] at a
    have g := a.comp (f:=fun t => x + L t) 0 b
    have c : (F ∘ fun t => x + L t) = fun _ => F (x.1,0) := by
      funext t
      exact (hF _).trans (by simp [L])
    rw [c,e] at g
    have w := DFunLike.congr_fun (g.unique (hasFDerivAt_const _ _)) z
    change fderiv ℝ F x (0,z) = 0 at w
    rw [show (lowRate x,z) = (lowRate x,(0 : Pair)) + ((0:Low),z) by simp,
      map_add,w,add_zero]
  · simp [fderiv_zero_of_not_differentiableAt d]

theorem pos_free (c : Coeff) (r : Remaining) (z : Pair) (x : Jet) :
    pos (config c r z) (quadratic c) (emptyPos 3) x =
      pos (config c r 0) (quadratic c) (emptyPos 3) (x.1,0) := by
  funext n i
  match n,i with
  | 0, _ | 1,0 | 1,1 | 1,_+2 | _+4,_ => rfl
  | 2,i | 3,i =>
    cases i <;> simp only [pos,posVec,atY,vCoeff,emptyPos] <;> split_ifs <;> rfl

theorem arc_free (c : Coeff) (r : Remaining) (z : Pair)
    (P : Jet → Series (Vec ℝ)) (hP : ∀ x : Jet, P x = P (x.1,0)) :
    arc (config c r z) P = arc (config c r 0) P := by
  funext x n i
  have t := formalD_free (F:=fun x => (P x n i).1) (fun x => by simp only [hP x]) z x
  have u := formalD_free (F:=fun x => (P x n i).2.1) (fun x => by simp only [hP x]) z x
  have v := formalD_free (F:=fun x => (P x n i).2.2) (fun x => by simp only [hP x]) z x
  simp only [arc,config,t,u,v]

theorem raw_zero (c : Coeff) (r : Remaining) (z : Pair) : raw c r z = raw c r 0 := by
  let P := pos (config c r 0) (quadratic c) (emptyPos 3)
  have e : pos (config c r z) (quadratic c) (emptyPos 3) = P :=
    funext fun x => (pos_free c r z x).trans (pos_free c r 0 x).symm
  have a := arc_free c r z P (pos_free c r 0)
  simp only [raw,completeLayers,e,completeLower,lower,divided,numerator,a]
  rfl

end QSR.Integration.Ord.Lead
