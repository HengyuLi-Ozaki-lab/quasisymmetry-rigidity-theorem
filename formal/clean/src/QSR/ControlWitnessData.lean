import QSR.Target
import Mathlib.Tactic

/-! Cartesian Solov'ev control, with one fixed flux level strictly below 1/4. -/
noncomputable section
namespace QSR.ControlWitness
open QSR.Target QSR.LocalJet Matrix Set

def q (x : V) : ℝ := (x 0)^2+(x 1)^2
def psi (x : V) : ℝ := ((q x-1)/2)^2+(x 2)^2
def omega : Set V := {x | psi x<1/16}
def toroidal (x : V) : ℝ := Real.sqrt (1-4*psi x)
def B (x : V) : V := ![(2*x 2*x 0-toroidal x*x 1)/q x,(2*x 2*x 1+toroidal x*x 0)/q x,1-q x]
def u (x : V) : V := ![-x 1,x 0,0]
def p (x : V) : ℝ := -2*psi x

end QSR.ControlWitness
