import Solve0y
import Trace0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bound0y
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

def Result (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (co : ConstantsIn O) : Prop :=
  let i := putConstant co
  let a := i (m.a:ℂ)
  let l := i (m.lam:ℂ)
  let ξ := i (tag m r:ℂ)
  let K0 := i (r.K₀:ℂ)
  r.p₂ 1=0 ∧ ∃ w x v s j y,
    Equal0v.Stationary h r O co w x 0 ∧ Reduces O (torque h) v ∧ Reduces O (P h) s ∧
    Reduces O (A h r) j ∧ (2*x-3*w)*j+source m r co w x v s=0 ∧
    Reduces O (correct h) y ∧ Reduces O (remove h) y ∧ y= -w*j/(2*x)^2 ∧
    ((x=w ∧ diff m r=2 ∧ 2*v=l ∧ y=full a l K0 ξ w s) ∨
      (2*x=w ∧ diff m r=1 ∧ s=2*a*(l-2*v) ∧ y=half a l K0 ξ w v))

theorem result (rows : FieldRows h r) (td : Tangent h r) (co : ConstantsIn O)
    (out : k h∉O) (ix : X h∈O) (it : torque h∈O) : Result h r O co := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨w,x,t,p,g,nx,_,_,_,_,ti,low,_⟩ := td O co out ix
  have et := ti.mp it
  subst t
  obtain ⟨q,v,s,rv,rs,es⟩ := low rfl
  obtain ⟨eq,_,e⟩ := labels g q
  obtain ⟨j,rj,row⟩ := bound rows g.base g.rx rv rs q eq
  have rf := (inputs g.base rv rs).1
  obtain ⟨yc,yr⟩ := measure g.base g.rx rj rf e nx
  refine ⟨eq,w,x,v,s,j,_,g,rv,rs,rj,row,yc,yr,rfl,?_⟩
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have sq := g.base.sq
  rw [FaceZ.constant,map_mul] at sq
  let i := putConstant co
  have dt : i (diff m r:ℂ)=i (r.p₂ 0:ℂ)-i (m.b:ℂ)*i (r.p₂ 2:ℂ)/i (m.a:ℂ) := by
    unfold diff
    push_cast
    simp only [map_sub,map_mul,map_div₀]
  have ht : i (tag m r:ℂ)=4*i (r.p₂ 0:ℂ)-2*i (m.b:ℂ)*i (r.p₂ 2:ℂ)/i (m.a:ℂ)-
      i (m.b:ℂ)*i (m.lam:ℂ) := by
    unfold tag
    push_cast
    simp only [map_sub,map_mul,map_div₀,map_ofNat]
  unfold source tail force at row
  dsimp only at row
  rw [eq,Complex.ofReal_zero,map_zero] at row
  rcases q with hx|hx
  · have ed := (label_eq g 2 (by rw [Complex.ofReal_ofNat,map_ofNat,hx])).1
    rw [ed,Complex.ofReal_ofNat,map_ofNat] at dt row
    exact Or.inl ⟨hx,ed,solve_full na g.base.nw sq dt.symm hx es ht row⟩
  · have ed := (label_eq g 1 (by rw [Complex.ofReal_one,map_one,one_mul,hx])).1
    rw [ed,Complex.ofReal_one,map_one] at dt row
    exact Or.inr ⟨hx,ed,solve_half na g.base.nw sq dt.symm hx es ht row⟩

end QSR.Integration.Ord.AxisField.Lower.Bound0y
