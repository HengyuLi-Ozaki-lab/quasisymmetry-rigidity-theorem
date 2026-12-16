import SolveTI
import TransferTI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTI
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps frame_x inputs normX normT term term_spec act coeff mainR mainH)
variable {E x y : K} {d v w a b : ResidueField O}


variable {i : ℂ} {c : ℝ}

theorem label {d : ResidueField O} (p : Panel h O E d) (r : Remaining)
    (xi : Bound0y.tag m r= -31/2) : ((((((2 * (putConstant p.co (m.a:ℂ))) * (putConstant p.co (m.b:ℂ))) * (putConstant p.co (m.lam:ℂ))) - ((8 * (putConstant p.co (m.a:ℂ))) * (putConstant p.co ((r.p₂ 0):ℂ)))) - (31 * (putConstant p.co (m.a:ℂ)))) + ((4 * (putConstant p.co (m.b:ℂ))) * (putConstant p.co ((r.p₂ 2):ℂ))))=0 := by
  have z : 2*m.a*m.b*m.lam-8*m.a*r.p₂ 0-31*m.a+4*m.b*r.p₂ 2=0 := by
    unfold Bound0y.tag at xi
    have na := m.a_ne
    field_simp at xi
    linear_combination -xi
  have j := congrArg ((putConstant p.co).comp Complex.ofRealHom) z
  simp only [map_mul,map_sub,map_add,map_ofNat,map_zero] at j
  change 2*putConstant p.co (m.a:ℂ)*putConstant p.co (m.b:ℂ)*putConstant p.co (m.lam:ℂ)-
    8*putConstant p.co (m.a:ℂ)*putConstant p.co (r.p₂ 0:ℂ)-31*putConstant p.co (m.a:ℂ)+
    4*putConstant p.co (m.b:ℂ)*putConstant p.co (r.p₂ 2:ℂ)=0 at j
  linear_combination j

theorem first (r : Remaining) (rows : FieldRows h r) (xi : Bound0y.tag m r= -31/2)
    (g : CommonTF.Local h O i (c:ℂ)) :
    Reduces O (U₀ h-realInclusion c*tilt h i)
      (putConstant g.co ((center m r c:ℂ)+i*(width m r c:ℂ)/2)) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨d,A,B,C,p,z,rd⟩ := actual g rows xi
  have w := z.transfer r
  have r0 := readR r w (CommonTF.rowR r rows g.hi g.nz)
  have h0 := readH r w (CommonTF.rowH r rows g.hi g.nz)
  have eq := solve ((map_ne_zero (putConstant p.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
    (CommonTB.root (putConstant p.co) g.hi) (label p r xi) z.transport r0 h0
  have ne := g.clock.ne
  have a : eps h i*k h^2/eps h i=U₀ h := mul_div_cancel_left₀ _ ne
  have b : turn (c:ℂ)/eps h i=realInclusion c*tilt h i := by
    rw [eps,div_inv_eq_mul];rfl
  rw [sub_div,a,b,eq] at rd
  unfold center width
  push_cast
  simp only [map_pow,map_add,map_mul,map_sub,map_neg,map_div₀,map_ofNat]
  exact rd

end CommonTI
end QSR.Integration.Ord.AxisField.Lower
