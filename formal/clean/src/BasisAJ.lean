import QuadAJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAJ
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem sign (co : ConstantsIn O) {v t : ResidueField O} (a ℓ : ℂ)
    (sq : (t*v)^2=(putConstant co a)^2) :
    ∃ s j : ℂ, putConstant co s= -2*(t*v) ∧ 4*a^2-s^2=0 ∧
      4*a*ℓ-s*j=0 ∧ 4*ℓ^2-j^2=0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with x|x
  · refine ⟨-2*a,-2*ℓ,?_,by ring,by ring,by ring⟩
    rw [map_mul,map_neg,map_ofNat,x]
  · refine ⟨2*a,2*ℓ,?_,by ring,by ring,by ring⟩
    rw [map_mul,map_ofNat,x]
    ring

theorem trans (co : ConstantsIn O) {w v : ResidueField O}
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v]) (a b : ℂ) :
    w≠0 ∧ 4*putConstant co a*putConstant co b+7*w^2≠0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have tw : Transcendental ℂ w := ind.transcendental 0
  constructor
  · intro eq
    rw [eq] at tw
    exact tw isAlgebraic_zero
  intro eq
  let q := Polynomial.X^2+Polynomial.C (4*a*b/7)
  have ev : Polynomial.aeval w q=0 := by
    rw [show q=Polynomial.X^2+Polynomial.C (4*a*b/7) from rfl,map_add,map_pow,
      Polynomial.aeval_X,Polynomial.aeval_C]
    change w^2+putConstant co (4*a*b/7)=0
    rw [map_div₀,map_mul,map_mul,map_ofNat,map_ofNat]
    linear_combination (1/7)*eq
  have z := transcendental_iff.mp tw q ev
  have h := congrArg (fun q : Polynomial ℂ => q.coeff 2) z
  simp [q,Polynomial.coeff_add,Polynomial.coeff_X_pow,Polynomial.coeff_C] at h

theorem readY {s : ℂ} {S : ResidueField O} (co : ConstantsIn O)
    (rs : putConstant co s=S) (j : Jet2g h O η s 0 0 0) :
    Reduces O (η*y2g h) S ∧ Reduces O (η^2*δ (y2g h)) 0 ∧
    Reduces O (η^3*δ (δ (y2g h))) 0 ∧ Reduces O (η^4*δ (δ (δ (y2g h)))) 0 := by
  have hs := co.specialize s
  rw [rs] at hs
  have z0 := j.z0
  have z1 := j.z1
  have z2 := j.z2
  have z3 := j.z3
  unfold z2g at z0 z1 z2 z3
  simp only [map_sub,Derivation.leibniz,smul_eq_mul,Derivation.map_algebraMap,mul_zero,add_zero]
    at z1 z2 z3
  refine ⟨?_,?_,?_,?_⟩
  · convert z0.add (hs.mul j.u0) using 1 <;> ring
  · convert z1.add (hs.mul j.u1) using 1 <;> ring
  · convert z2.add (hs.mul j.u2) using 1 <;> ring
  · convert z3.add (hs.mul j.u3) using 1 <;> ring

theorem wStep {s t w : ResidueField O} (co : ConstantsIn O) (g : Tangent69 h O η)
    (hw : Reduces O (W h) w) (ht : Reduces O (η*k h^2) t) (nt : t≠0)
    (hy : Reduces O (η*y2g h) s) :
    Reduces O (δ (W h)) (s/t-w^2-putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)) ∧
      Pair74 h O η 1 w 0 := by
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw := lo (first_coords h).2.1
  have r := ((hy.div ht nt).sub (hw.pow 2)).sub ((co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ)))
  have eq : (η*y2g h)/(η*k h^2)-W h^2-q68 h=δ (W h) := by
    have nk : k h≠0 := inc_ne (curvature_nonzero h)
    have ne := g.ne
    unfold y2g S74
    field_simp
    ring
  unfold q68 at eq
  rw [eq] at r
  refine ⟨r,_,mw,by rwa [one_mul],?_⟩
  rw [one_mul]
  simpa only [zero_mul] using g.tiny.mul r

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
