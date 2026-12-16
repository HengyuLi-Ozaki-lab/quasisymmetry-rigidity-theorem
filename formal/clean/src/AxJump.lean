import Delta
noncomputable section
namespace QSR.Integration.Ord.Lead.Var
open QSR.Projection QSR.Projection.Gauged

abbrev SV := Series (Vec ℝ)
def bump (x : Jet) (z : Pair) : Jet := (x.1, x.2 + z)
def jump (c : Coeff) (y : Low) (z : Pair) : SV
  | 2,0 => (0,u0 y z,vh c y z)
  | 2,1 => (0,u1 y z,v0 y z)
  | 2,2 => (0,u2 z,v1 y z)
  | _,_ => 0

variable (c : Coeff) (y : Low) (z : Pair)
def T : Fin 4 → ℝ := ![T0 c y z,T1 c y z,T2 y z,T3 y z]
def L : Fin 3 → ℝ := ![L1 c y z,L2 c y z,L3 c y z]

end QSR.Integration.Ord.Lead.Var
