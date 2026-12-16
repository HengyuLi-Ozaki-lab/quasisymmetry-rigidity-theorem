import Final0t
import ScreenZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0u
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack FaceZ Time0t Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 360000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {x y w : ResidueField O}

structure Base (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O)
    (w : ResidueField O) : Prop where
  rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1
  closed : intrinsic h = L h 3
  out : k h∉O
  tng : TangentT1 h O
  still : ∀ z ∈ intrinsic h, z∈O → Reduces O (δ z) 0
  shear : Reduces O (W h) w
  sq : w^2= -FaceZ.constant h co
  nw : w≠0
  tm : Reduces O (torque h/k h^2) 0

theorem setup (co : ConstantsIn O)
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (closed : intrinsic h = L h 3) (ends : EndsW0j h)
    (out : k h∉O) (mx : X h∈O) : ∃ w, Base h O co w := by
  obtain ⟨g,hg⟩ := generator h closed
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  obtain ⟨lg,d⟩ := pole_clockW0 hg rank co mk out
    (show 1*δ (k h)/k h∈O by rw [one_mul];exact mx)
  simp only [one_mul] at d
  obtain ⟨e,one,_,te⟩ := pole_inverse out
  have t : Reduces O (k h)⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left one,te⟩
  have ratio := smulW1f t mx
  rw [mul_comm,←div_eq_mul_inv] at ratio
  obtain ⟨_,su,w,rw,eq⟩ := (ends O co out).resolve_right (fun z => z.1 mx)
  have ra := co.specialize (m.a:ℂ)
  have na : putConstant co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have rt := su.div ra na
  rw [zero_div,U,mul_div_assoc,mul_div_cancel_left₀ _ (ra.nonzero na)] at rt
  have nb : putConstant co (m.b:ℂ)≠0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul m.laws.elliptic.ne'))
  refine ⟨w,rank,closed,out,⟨mx,ratio,lg,fun _ => stableT1 lg⟩,d,rw,?_,?_,rt⟩
  · rw [FaceZ.constant,map_mul];exact eq
  · intro v
    have z := (mul_ne_zero na nb)
    rw [v,zero_pow (by decide : 2≠0),eq_comm,neg_eq_zero] at eq
    exact z eq

variable {co : ConstantsIn O}

theorem Base.strict (d : Base h O co w) {z : K} (mz : z∈intrinsic h)
    (nz : z≠0) (sz : Reduces O z 0) {v : ResidueField O}
    (rv : Reduces O (δ z/z) v) (rx : Reduces O (X h) x) :
    ∃ r : ℚ, 0<r ∧ v= -(r:ResidueField O)*x := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nX : X h≠0 := by
    intro q
    have dk := (div_eq_zero_iff.mp q).resolve_right nk
    obtain ⟨c,e⟩ := (constant_iff _).mp dk
    exact d.out (e.symm ▸ co c)
  have p : η*X h=1 := inv_mul_cancel₀ nX
  obtain ⟨g,hg⟩ := generator h d.closed
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  obtain ⟨lg,all⟩ := pole_clockW0 hg d.rank co mk d.out
    (show η*δ (k h)/k h∈O by rw [mul_div_assoc];exact p.symm ▸ O.one_mem)
  obtain ⟨t,e,_,small⟩ := pole_inverse d.out
  have st : Reduces O (k h)⁻¹ 0 := ⟨t,eq_inv_of_mul_eq_one_left e,small⟩
  have fin := pole_finiteW0 hg d.rank co mk d.out
  have inc0 (z : K) (hz : z∈(⊥ : IntermediateField ℂ K)) : z∈O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact co c
  have de (z : K) (hz : z∈(⊥ : IntermediateField ℂ K)) : Reduces O (η*δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have dt : Reduces O (η*δ ((k h)⁻¹)/(k h)⁻¹) (-1) := by
    have q : η*δ ((k h)⁻¹)/(k h)⁻¹ = -(η*X h) := by
      rw [Derivation.leibniz_inv,smul_eq_mul,X]
      field_simp
      ring
    rw [q,p]
    exact (Reduces.one O).neg
  obtain ⟨a,rr⟩ : ∃ a, Reduces O (η*δ z/z) a := ⟨_,Reduces.self (⟨_,lg _ mz⟩:O)⟩
  obtain ⟨r,pr,eq⟩ := posIW1i (strictSlopeW1i (D:=δ) fin.1 fin.2.1 inc0 (inv_ne_zero nk) st rfl
      de lg all dt mz nz sz rr)
  have t := rr.mul rx
  rw [div_mul_eq_mul_div,mul_right_comm,p,one_mul] at t
  refine ⟨r,pr,?_⟩
  rw [←eq,neg_neg]
  exact rv.unique t

end QSR.Integration.Ord.AxisField.Lower.Time0u
