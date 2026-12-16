import NativeRows2f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

local instance primeRows2f : Fact (Nat.Prime 101) := ⟨by decide +kernel⟩

private theorem coord2f : phi2f Polynomial.X = 1 := by
  simp [phi2f]


private theorem coeffmatch2f 
    (w : ZMod 101 → List (ZMod 101 × MonW2e)) (r : NR2f)
    (goal : List (ZMod 101 × MonW2e)) (pr : goal = w (phi2f Polynomial.X))
    (eq : cast2f r = w 1) : cast2f r = goal :=
  eq.trans ((congrArg w coord2f.symm).trans pr.symm)

private theorem transcribe02f : cast2f natRow02f = specW2e phi2f formal0W2e := by
  exact coeffmatch2f coeff0W2e natRow02f _ (spec0W2e phi2f) (by
    simp only [cast2f,natRow02f,List.map_cons,List.map_nil,coeff0W2e,List.cons.injEq,Prod.mk.injEq]
    repeat' first | apply And.intro | rfl | decide +kernel)


private theorem transcribe12f : cast2f natRow12f = specW2e phi2f formal1W2e := by
  exact coeffmatch2f coeff1W2e natRow12f _ (spec1W2e phi2f) (by
    simp only [cast2f,natRow12f,List.map_cons,List.map_nil,coeff1W2e,List.cons.injEq,Prod.mk.injEq]
    repeat' first | apply And.intro | rfl | decide +kernel)


private theorem transcribe22f : cast2f natRow22f = specW2e phi2f formal2W2e := by
  exact coeffmatch2f coeff2W2e natRow22f _ (spec2W2e phi2f) (by
    simp only [cast2f,natRow22f,List.map_cons,List.map_nil,coeff2W2e,List.cons.injEq,Prod.mk.injEq]
    repeat' first | apply And.intro | rfl | decide +kernel)


private theorem transcribe32f : cast2f natRow32f = specW2e phi2f formal3W2e := by
  exact coeffmatch2f coeff3W2e natRow32f _ (spec3W2e phi2f) (by
    simp only [cast2f,natRow32f,List.map_cons,List.map_nil,coeff3W2e,List.cons.injEq,Prod.mk.injEq]
    repeat' first | apply And.intro | rfl | decide +kernel)


private theorem pick2f (P : NR2f → ZRowW2e → Prop) (i : Fin 304)
    (a : P natRow02f formal0W2e) (b : P natRow12f formal1W2e)
    (c : P natRow22f formal2W2e) (d : P natRow32f formal3W2e) : P (nr2f i) (fixedW2e i) := by
  unfold nr2f fixedW2e
  split_ifs
  · exact a
  · exact b
  · exact c
  · exact d

theorem cast_nr2f (i : Fin 304) : cast2f (nr2f i) = specW2e phi2f (fixedW2e i) :=
  pick2f (fun x y => cast2f x = specW2e phi2f y) i
    transcribe02f transcribe12f transcribe22f transcribe32f


private theorem allBoundsNR2f : ∀ i : Fin 304,
    dot2f (shiftW2e i) (fun _ => 1) (nr2f i) ≤ 5000 := by decide +kernel

theorem bound_nr2f (i : Fin 304) :
    dot2f (shiftW2e i) (fun _ => 1) (nr2f i) ≤ 5000 := allBoundsNR2f i

end QSR.Integration.Ord.AxisField.Lower

