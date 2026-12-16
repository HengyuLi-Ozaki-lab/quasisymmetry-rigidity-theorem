import AnchorW2e
import IndicesW2e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]

theorem coverW2e (m : MonW2e) (h : weightedW2e m = 13) :
    holeW2e m ∨ ∃ j, colW2e j = m := by
  obtain ⟨a,b,c,d⟩ := m
  change a+b+c+2*d = 13 at h
  have t : checkMonW2e b c d = true :=
    allW2e ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩
  have e : ¬ b+c+2*d>13 := by omega
  have f : 13-(b+c+2*d)=a := by omega
  simp only [checkMonW2e,if_neg e,f,decide_eq_true_eq] at t
  rcases t with h₀|h₁|h₂|h₃|good
  · exact .inl (.inl h₀)
  · exact .inl (.inr (.inl h₁))
  · exact .inl (.inr (.inr (.inl h₂)))
  · exact .inl (.inr (.inr (.inr h₃)))
  · exact .inr ⟨_,good⟩

theorem weight_addW2e (m n : MonW2e) :
    weightedW2e (m+n) = weightedW2e m + weightedW2e n := by
  simp only [weightedW2e,Prod.fst_add,Prod.snd_add]
  omega

noncomputable def fixedW2e (i : Fin 304) : ZRowW2e :=
  if i.val < 125 then formal0W2e else if i.val < 216 then formal1W2e else
  if i.val < 268 then formal2W2e else formal3W2e

theorem chosenFixedW2e (i : Fin 304) : chosenW2e (shiftW2e i) (fixedW2e i) := by
  have h := shapeW2e i
  unfold fixedW2e
  by_cases a : i.val < 125
  · have b : i.val < 216 := by omega
    rw [if_pos a]
    rw [if_pos b] at h
    exact .inl ⟨h,rfl⟩
  rw [if_neg a]
  by_cases b : i.val < 216
  · rw [if_pos b]
    rw [if_pos b] at h
    exact .inr (.inl ⟨h,rfl⟩)
  rw [if_neg b]
  rw [if_neg b] at h
  by_cases c : i.val < 268
  · rw [if_pos c]
    rw [if_pos c] at h
    exact .inr (.inr (.inl ⟨h,rfl⟩))
  rw [if_neg c]
  rw [if_neg c] at h
  exact .inr (.inr (.inr ⟨h,rfl⟩))

theorem enoughW2e {u : MonW2e} {xs : ZRowW2e} (ok : chosenW2e u xs) :
    supportW2e colW2e u xs := by
  intro z hz
  apply coverW2e
  rw [weight_addW2e]
  rcases ok with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩
  · have d : formal0W2e.all (fun z => decide (weightedW2e z.2 = 4)) = true := by decide +kernel
    have g := of_decide_eq_true ((List.all_eq_true.mp d) z hz)
    rw [e,g]
  · have d : formal1W2e.all (fun z => decide (weightedW2e z.2 = 4)) = true := by decide +kernel
    have g := of_decide_eq_true ((List.all_eq_true.mp d) z hz)
    rw [e,g]
  · have d : formal2W2e.all (fun z => decide (weightedW2e z.2 = 5)) = true := by decide +kernel
    have g := of_decide_eq_true ((List.all_eq_true.mp d) z hz)
    rw [e,g]
  · have d : formal3W2e.all (fun z => decide (weightedW2e z.2 = 6)) = true := by decide +kernel
    have g := of_decide_eq_true ((List.all_eq_true.mp d) z hz)
    rw [e,g]

theorem testFixedW2e : testW2e colW2e shiftW2e fixedW2e := by
  refine ⟨?_, ⟨54,targetW2e⟩,fun i => ⟨chosenFixedW2e i,enoughW2e (chosenFixedW2e i)⟩⟩
  intro i j h
  have g := injW2e i
  rw [h,injW2e] at g
  exact g.symm


noncomputable def residueW2e {n : ℕ} (col shift : Fin n → MonW2e)
    (rows : Fin n → ZRowW2e) : ZMod 101 :=
  ((Polynomial.eval₂RingHom (Int.castRingHom (ZMod 101)) (1:ZMod 101)).mapMatrix
    (squareW2e col shift rows)).det

theorem residue_zeroW2e (h : singularW2e) {n : ℕ} {col shift : Fin n → MonW2e}
    {rows : Fin n → ZRowW2e} (t : testW2e col shift rows) :
    residueW2e col shift rows = 0 := by
  unfold residueW2e
  exact singular_specW2e h t (Polynomial.eval₂RingHom (Int.castRingHom (ZMod 101)) (1:ZMod 101))

theorem fixed_singularW2e (h : singularW2e) :
    residueW2e colW2e shiftW2e fixedW2e = 0 :=
  residue_zeroW2e h testFixedW2e

end QSR.Integration.Ord.AxisField.Lower
