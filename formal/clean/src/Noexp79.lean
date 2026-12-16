import Lift79
import Exp79
import ResidueD79
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem noexp79 (rank : Algebra.trdeg ℂ (intrinsic h) = 3)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O η)
    {w t z β : ResidueField O}
    (tw : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
      Transcendental ℂ w)
    (dw : Pair74 h O η 1 w 0) (dt : Pair74 h O η 1 t β)
    (dz : Pair74 h O η 1 z (β*z)) (nb : β ≠ 0) (nz : z ≠ 0) : False := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  obtain ⟨L,D,mem,pair⟩ := residue_D79 h co g
  have lift {x d : ResidueField O} (p : Pair74 h O η 1 x d) :
      ∃ a : L, (a:ResidueField O)=x ∧ (D a:ResidueField O)=d := by
    have mx : x ∈ L := by
      obtain ⟨y,my,r,_⟩ := p
      rw [one_mul] at r
      exact (mem x).mpr ⟨y,my,r⟩
    exact ⟨⟨x,mx⟩,rfl,Pair74.unique79 g (pair ⟨x,mx⟩) p⟩
  obtain ⟨W,rfl,dw'⟩ := lift dw
  obtain ⟨T,rfl,dt'⟩ := lift dt
  obtain ⟨Z,rfl,dz'⟩ := lift dz
  subst β
  have ne : D T ≠ 0 := fun e => nb (by rw [e];rfl)
  have nz' : Z ≠ 0 := fun e => nz (by rw [e];rfl)
  have wd : D W = 0 := Subtype.ext dw'
  have zd : D Z = D T * Z := Subtype.ext dz'
  have wt : Transcendental ℂ W := by
    intro alg
    exact tw ((isAlgebraic_algHom_iff L.val L.val.injective).mpr alg)
  let d : Derivation ℂ L L := (D T)⁻¹ • D
  have w0 : d W = 0 := by change (D T)⁻¹ * D W = 0;rw [wd,mul_zero]
  have t1 : d T = 1 := inv_mul_cancel₀ ne
  have z1 : d Z = Z := by change (D T)⁻¹ * D Z = Z;rw [zd,inv_mul_cancel_left₀ ne]
  have ind := exp_independent79 d wt w0 t1 z1 nz'
  have bound := residue_rank79 co (show k h ∈ intrinsic h from (intrinsic_jets h 0).1)
    (inc_ne (curvature_nonzero h)) st (L.val ∘ ![W,T,Z])
    (fun i => (mem _).mp ((![W,T,Z] i : L).property)) (ind.map' (f:=L.val) L.val.injective)
  rw [rank] at bound
  norm_num at bound

end QSR.Integration.Ord.AxisField.Lower
