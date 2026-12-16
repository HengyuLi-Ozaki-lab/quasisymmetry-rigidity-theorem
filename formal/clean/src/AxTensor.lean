import AxJump
noncomputable section
namespace QSR.Integration.Ord.Lead.Var
open QSR.Projection QSR.Projection.Gauged

variable (c : Coeff) (y : Low) (z : Pair)
def N (p : Params ℝ Jet) (V F : SV) : SV := conv scale (current p) V + jterm p F
def radialPart (p : Params ℝ Jet) (V F : SV) (a : Fin 4) :=
  -(conv dot (N p V F) (radial F) 3 a.val -
      conv (· * ·) (density p) (radialTarget p) 3 a.val) / (↑(3:ℕ):ℝ)
def longPart (p : Params ℝ Jet) (V F : SV) (a : Fin 4) :=
  conv dot (N p V F) V 3 a.val -
      conv (· * ·) (density p) (strengthPair p) 3 a.val
def volPart (p : Params ℝ Jet) (V F : SV) (a : Fin 3) :=
  conv dot V (conv cross (dX F) (dY F)) 2 a.val - density p 2 a.val

structure FirstData (V F : SV) : Prop where
  f00 : F 0 0 = 0
  f01 : ∀ i, F 0 (i+1) = 0
  f10 : F 1 0 = (0,1/k y,k y*j y)
  f11 : F 1 1 = (0,0,k y)
  f12 : ∀ i, F 1 (i+2) = 0
  v00 : V 0 0 = (1,0,0)
  v01 : ∀ i, V 0 (i+1) = 0
  v10 : V 1 0 = (-1,U₀ c y,V₀ c y)
  v11 : V 1 1 = (0,W₀ c y,d y)
  v12 : ∀ i, V 1 (i+2) = 0

variable (r : Remaining) (V F : SV) (h : FirstData c y V F)
open private cc00 cc01 cc02 cc03 cc10 cc11 cc12 cc13 cc20 cc21 cc22 cc23 cc30 cc31 cc32 cc33 from LeadCubic
theorem now (p : Params ℝ Jet) : current p 0 0 = 1 ∧ ∀ n, current p 0 (n+1) = 0 := by
  simp [current,density,form,term,ψ]
include h
set_option maxHeartbeats 1300000

theorem rad_jump (a : Fin 4) :
    radialPart (config c r 0) (V + jump c y z) F a =
    radialPart (config c r 0) V F a + T c y z a := by
  fin_cases a <;>
    norm_num [radialPart,N,cc00,cc01,cc02,cc03,cc10,cc11,cc12,cc13,cc20,cc21,cc22,cc23,cc30,cc31,cc32,cc33,jump,h.f00,h.f01,h.f10,h.f11,h.f12,
      T,T0,T1,T2,T3,dot,radial,scale,(now _).1,(now _).2] <;> ring!

theorem lng_jump (a : Fin 3) :
    longPart (config c r 0) (V + jump c y z) F a.succ =
    longPart (config c r 0) V F a.succ + L c y z a := by
  fin_cases a <;>
    norm_num [longPart,N,cc00,cc01,cc02,cc03,cc10,cc11,cc12,cc13,cc20,cc21,cc22,cc23,cc30,cc31,cc32,cc33,jump,h.f00,h.f01,h.f10,h.f11,h.f12,
      h.v00,h.v01,h.v10,h.v11,h.v12,L,L1,L2,L3,lng,dot,scale,(now _).1,(now _).2,
      jterm,V₁,Z₁,W₁,show (config c r 0).a = c.a from rfl,show (config c r 0).b = c.b from rfl] <;> ring!

theorem vol_jump (a : Fin 3) :
    volPart (config c r 0) (V + jump c y z) F a = volPart (config c r 0) V F a := by
  fin_cases a <;>
    norm_num [volPart,cc00,cc01,cc02,cc03,cc10,cc11,cc12,cc13,cc20,cc21,cc22,cc23,cc30,cc31,cc32,cc33,jump,h.f10,h.f11,h.f12,
      dot,cross,dX,dY,scale]

end QSR.Integration.Ord.Lead.Var
