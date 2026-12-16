import FinalW2d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 54000

variable {F : Type} [Field F]

abbrev MonW2e := ℕ × ℕ × ℕ × ℕ

noncomputable def vectorW2e (s p c q : F) (v : MonW2e) : F :=
  s^v.1*p^v.2.1*c^v.2.2.1*q^v.2.2.2

noncomputable def formW2e (u : MonW2e) (v : MonW2e → F) : List (F × MonW2e) → F
  := @List.rec _ (fun _ => F) 0 (fun z _ r => z.1*v (u+z.2)+r)

theorem fNilW2e (u : MonW2e) (v : MonW2e → F) :
    formW2e u v [] = 0 := rfl

theorem fConsW2e (u : MonW2e) (v : MonW2e → F) (b : F) (x : MonW2e) (xs : List (F × MonW2e)) :
    formW2e u v ((b,x)::xs) = b*v (u+x) + formW2e u v xs := rfl

theorem vecAddW2e (s p c q : F) (u v : MonW2e) :
    vectorW2e s p c q (u+v) = vectorW2e s p c q u * vectorW2e s p c q v := by
  simp only [vectorW2e,Prod.fst_add,Prod.snd_add,pow_add]
  ring

theorem expandW2e (u : MonW2e) (s p c q : F) (xs : List (F × MonW2e)) :
    formW2e u (vectorW2e s p c q) xs =
      vectorW2e s p c q u * formW2e 0 (vectorW2e s p c q) xs := by
  induction xs with
  | nil => simp [fNilW2e]
  | cons z zs ih =>
    obtain ⟨a,x⟩ := z
    rw [fConsW2e,fConsW2e,zero_add,vecAddW2e,ih]
    ring

theorem axpyW2e (u : MonW2e) (a : F) (v w : MonW2e → F)
    (xs : List (F × MonW2e)) :
    formW2e u (fun x => v x - a*w x) xs =
      formW2e u v xs - a * formW2e u w xs := by
  induction xs with
  | nil => simp [fNilW2e]
  | cons z zs ih =>
    obtain ⟨b,x⟩ := z
    rw [fConsW2e,fConsW2e,fConsW2e,ih]
    ring

noncomputable def weightedW2e (u : MonW2e) := u.1+u.2.1+u.2.2.1+2*u.2.2.2
noncomputable def blockW2e (n : ℕ) (xs : List (F × MonW2e)) (v : MonW2e → F) : Prop :=
  ∀ u : MonW2e, weightedW2e u = n → formW2e u v xs = 0

theorem killW2e (s p c q : F) (n : ℕ) (xs : List (F × MonW2e))
    (h : formW2e 0 (vectorW2e s p c q) xs = 0) :
    blockW2e n xs (vectorW2e s p c q) := by
  intro u _
  rw [expandW2e,h,mul_zero]

theorem reduceW2e {n : ℕ} {xs : List (F × MonW2e)} {v w : MonW2e → F}
    (a : F) (h : blockW2e n xs v) (g : blockW2e n xs w) :
    blockW2e n xs (fun x => v x - a*w x) := by
  intro u e
  rw [axpyW2e,h u e,g u e,mul_zero,sub_zero]

end QSR.Integration.Ord.AxisField.Lower

