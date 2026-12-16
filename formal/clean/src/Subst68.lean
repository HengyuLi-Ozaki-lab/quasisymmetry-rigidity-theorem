import Eval68
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
open Fast Pack

noncomputable def subst68 (i : ℕ) : Expr68 :=
  Nat.casesOn (motive := fun _ => Expr68) i ((.atom 0)) (fun i =>
  Nat.casesOn (motive := fun _ => Expr68) i ((.atom 1)) (fun i =>
  Nat.casesOn (motive := fun _ => Expr68) i ((.atom 3)) (fun i =>
  Nat.casesOn (motive := fun _ => Expr68) i ((.add (.pow (.atom 3) 2) (.atom 5))) (fun i =>
  Nat.casesOn (motive := fun _ => Expr68) i ((.add (.add (.pow (.atom 3) 3) (.mul (.mul (.lit 3) (.atom 3)) (.atom 5))) (.atom 7))) (fun i =>
  Nat.casesOn (motive := fun _ => Expr68) i ((.add (.add (.neg (.atom 0)) (.neg (.mul (.lit 2) (.atom 2)))) (.neg (.pow (.atom 1) 2)))) (fun i =>
  Nat.casesOn (motive := fun _ => Expr68) i ((.add (.add (.add (.add (.mul (.mul (.lit 2) (.atom 0)) (.atom 1)) (.mul (.mul (.lit 4) (.atom 2)) (.atom 1))) (.mul (.mul (.lit 4) (.atom 2)) (.atom 3))) (.neg (.mul (.mul (.lit 2) (.atom 2)) (.atom 4)))) (.mul (.lit 2) (.pow (.atom 1) 3)))) (fun i =>
  Nat.casesOn (motive := fun _ => Expr68) i ((.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.neg (.lit 2)) (.pow (.atom 0) 2)) (.neg (.mul (.mul (.lit 8) (.atom 0)) (.atom 2)))) (.neg (.mul (.mul (.lit 8) (.atom 0)) (.pow (.atom 1) 2)))) (.mul (.mul (.lit 4) (.atom 5)) (.atom 2))) (.neg (.mul (.mul (.lit 2) (.atom 6)) (.atom 2)))) (.neg (.mul (.lit 8) (.pow (.atom 2) 2)))) (.neg (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 1) 2)))) (.neg (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 1)) (.atom 3)))) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 1)) (.atom 4))) (.neg (.mul (.mul (.lit 8) (.atom 2)) (.pow (.atom 3) 2)))) (.mul (.mul (.mul (.lit 8) (.atom 2)) (.atom 3)) (.atom 4))) (.neg (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 4) 2)))) (.neg (.mul (.lit 6) (.pow (.atom 1) 4))))) (fun _ =>
  (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.lit 16) (.pow (.atom 0) 2)) (.atom 1)) (.mul (.mul (.mul (.lit 64) (.atom 0)) (.atom 2)) (.atom 1))) (.mul (.mul (.mul (.lit 24) (.atom 0)) (.atom 2)) (.atom 3))) (.neg (.mul (.mul (.mul (.lit 12) (.atom 0)) (.atom 2)) (.atom 4)))) (.mul (.mul (.lit 40) (.atom 0)) (.pow (.atom 1) 3))) (.mul (.mul (.lit 4) (.atom 7)) (.atom 2))) (.neg (.mul (.mul (.lit 2) (.atom 8)) (.atom 2)))) (.neg (.mul (.mul (.mul (.lit 8) (.atom 5)) (.atom 2)) (.atom 1)))) (.neg (.mul (.mul (.mul (.lit 24) (.atom 5)) (.atom 2)) (.atom 3)))) (.mul (.mul (.mul (.lit 12) (.atom 5)) (.atom 2)) (.atom 4))) (.mul (.mul (.mul (.lit 4) (.atom 6)) (.atom 2)) (.atom 1))) (.mul (.mul (.mul (.lit 12) (.atom 6)) (.atom 2)) (.atom 3))) (.neg (.mul (.mul (.mul (.lit 6) (.atom 6)) (.atom 2)) (.atom 4)))) (.mul (.mul (.lit 64) (.pow (.atom 2) 2)) (.atom 1))) (.mul (.mul (.lit 48) (.pow (.atom 2) 2)) (.atom 3))) (.neg (.mul (.mul (.lit 24) (.pow (.atom 2) 2)) (.atom 4)))) (.mul (.mul (.lit 80) (.atom 2)) (.pow (.atom 1) 3))) (.mul (.mul (.mul (.lit 40) (.atom 2)) (.pow (.atom 1) 2)) (.atom 3))) (.neg (.mul (.mul (.mul (.lit 20) (.atom 2)) (.pow (.atom 1) 2)) (.atom 4)))) (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 1)) (.pow (.atom 3) 2))) (.neg (.mul (.mul (.mul (.mul (.lit 16) (.atom 2)) (.atom 1)) (.atom 3)) (.atom 4)))) (.mul (.mul (.mul (.lit 4) (.atom 2)) (.atom 1)) (.pow (.atom 4) 2))) (.mul (.mul (.lit 16) (.atom 2)) (.pow (.atom 3) 3))) (.neg (.mul (.mul (.mul (.lit 24) (.atom 2)) (.pow (.atom 3) 2)) (.atom 4)))) (.mul (.mul (.mul (.lit 12) (.atom 2)) (.atom 3)) (.pow (.atom 4) 2))) (.neg (.mul (.mul (.lit 2) (.atom 2)) (.pow (.atom 4) 3)))) (.mul (.lit 24) (.pow (.atom 1) 5)))))))))))

variable {F : Type} [Field F]
theorem expanded_eq68 (c w u x y dx dy ddx ddy : F) :
    (fun i => (subst68 i).read (at68 c w u x y dx dy ddx ddy)) =
      expanded68 c w u x y dx dy ddx ddy := by
  funext i
  simp only [expanded68,w1_68,w2_68,w3_68,w4_68,sub_eq_add_neg]
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  cases i
  · rfl
  rename_i i
  rfl

end QSR.Integration.Ord.AxisField.Lower
