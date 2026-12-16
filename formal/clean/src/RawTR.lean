import TracerTQ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTR
open FaceZ





open CommonTQ Series0ax Labels0au
variable {F : Type} [Field F] [CharZero F]
variable {σ : ℕ→F} {d0 : Vec}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000000
set_option maxRecDepth 360000

def Input (σ : ℕ→F) (d : Vec) : Prop := ∀ i, PackT.Correct σ (σ i) (d i)

noncomputable def slot (L v u x t : ℕ→F) (d : F) (i : ℕ) : F :=
  if i=0 then L 2 else if i=1 then L 4 else if i=2 then L 3 else
  if i<15 then L (i+2) else if i=15 then t 0 else if i=16 then d else
  if i≤21 then v (i-16) else if i≤26 then u (i-21) else if i≤31 then x (i-26) else
  t (i-31)

noncomputable def labR (d : Vec) (n : ℕ) :=
  if n=2 then d 0 else if n=3 then d 2 else if n=4 then d 1 else d (n-2)

noncomputable def seq (d : Vec) (k : ℕ) (x : PackT.Data) (n : ℕ) : PackT.Data :=
  if n=0 then x else if n≤5 then d (n+k) else .bad

noncomputable def aV (d : Vec) := seq d 16 (.lit 1)
noncomputable def aU (d : Vec) := seq d 21 (run d (.div (.neg (.lit 57904)) (.lit 3711)))
noncomputable def aX (d : Vec) := seq d 26 (.neg (.lit 1))
noncomputable def aT (d : Vec) := seq d 31 (d 15)

noncomputable def slotsR (d : Vec) := chart (labR d) (aV d) (aU d) (aX d) (aT d)

noncomputable def dV (d : Vec) : Vec := projV (labR d) (aV d) (aU d) (aT d)
noncomputable def dU (d : Vec) : Vec := projU (aV d) (aU d) (aX d)
noncomputable def dR (d : Vec) : Vec := vectorize (slotsR d) exactR
noncomputable def dH (d : Vec) : Vec := vectorize (slotsR d) exactH
noncomputable def dG (d : Vec) : Vec := vectorize (slotsR d) exactG
noncomputable def dF (d : Vec) : Vec :=
  Series0ax.plus (vectorize (slotsR d) exactF) (boxF (aU d) (d 16))

structure Rows (σ : ℕ→F) (d : Vec) : Prop where
  velo : ∀ n, PackT.Correct σ 0 (dV d n)
  mass : ∀ n, PackT.Correct σ 0 (dU d n)
  rowR : ∀ n, PackT.Correct σ 0 (dR d n)
  rowH : ∀ n, PackT.Correct σ 0 (dH d n)
  rowG : ∀ n<6, PackT.Correct σ 0 (dG d n)
  rowF : ∀ n<4, PackT.Correct σ 0 (dF d n)

end CommonTR
end QSR.Integration.Ord.AxisField.Lower
