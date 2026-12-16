import Scale0ai

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 230000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t z : K} {n : ℕ} {ι ξ T J d v C D : ResidueField O}
open EndW0r Time0s Time0t
open Time0s EndW0r Time0t
theorem Locus.strict {m₀ : ℕ} {g : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (f : Locus h O e i ι ξ 1 d v)
    (s : K) (ms : s∈intrinsic h) (nz : s≠0) (sz : Reduces O s 0)
    (w : ResidueField O) (sw : Reduces O (e*δ s/s) w) : PosIW1i (-w) := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have inc0 (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : z ∈ O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact f.co c
  have de (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : Reduces O (e * δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have nt := f.ne
  have pole := (small_iff nt).mp f.te
  have dt : Reduces O (e*δ (e⁻¹)⁻¹/(e⁻¹)⁻¹) (-1) := by
    rw [inv_inv,mul_div_cancel_left₀ _ nt]
    exact f.re
  have fin := pole_finiteW0 gen rank f.co (inv_mem f.me) pole
  exact posIW1i (strictSlopeW1i (D:=δ) fin.1 fin.2.1 inc0 (inv_ne_zero (inv_ne_zero nt))
    (by rw [inv_inv];exact f.te) rfl de f.lg f.still dt ms nz sz sw)

theorem Locus.strict_pole {m₀ : ℕ} {g : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (f : Locus h O e i ι ξ 1 d v) {w : ResidueField O} {s : K}
    (ms : s∈intrinsic h) (ns : s∉O) (sw : Reduces O (e*δ s/s) w) : PosIW1i w := by
  have nz : s≠0 := fun z => ns (z.symm ▸ O.zero_mem)
  have small : Reduces O s⁻¹ 0 := (small_iff (inv_ne_zero nz)).mpr (by rwa [inv_inv])
  have slope : Reduces O (e*δ s⁻¹/s⁻¹) (-w) := by
    convert sw.neg using 1
    rw [Derivation.leibniz_inv,smul_eq_mul]
    field_simp
    ring
  simpa only [neg_neg] using f.strict gen rank _ (inv_mem ms) (inv_ne_zero nz) small _ slope

theorem Locus.safe {m₀ : ℕ} {g : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (f : Locus h O e i ι ξ 1 d 0) (good : Q h i∈O) :
    ShearGd.Z h i∈O := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  by_contra out
  let Z := ShearGd.Z h i
  have nz : Z≠0 := fun z => out (by change Z∈O;rw [z];exact O.zero_mem)
  have iz : Reduces O Z⁻¹ 0 := (small_iff (inv_ne_zero nz)).mpr (by rwa [inv_inv])
  have m2 : (2:K)∈O := by simpa only [map_ofNat] using f.co (2:ℂ)
  have hq : q68 h∈O := O.toSubring.mul_mem (f.co _) (f.co _)
  have small : Reduces O (e*δ Z⁻¹/Z⁻¹) 0 := by
    have a := smulW1f f.te (O.toSubring.mul_mem hq (as_member iz))
    have b := smulW1f f.te (O.toSubring.mul_mem (O.toSubring.mul_mem
      (O.toSubring.mul_mem m2 (show realInclusion m.a∈O from f.co _)) good) (as_member iz))
    have d : δ Z= -Z^2-q68 h-2*realInclusion m.a*Q h i := f.der
    have zz : Reduces O (e*Z) 0 := by simpa only [neg_zero] using f.rz
    convert saddW1f (saddW1f zz a) b using 1
    rw [Derivation.leibniz_inv,smul_eq_mul,d]
    field_simp
    ring
  exact nonzeroIW1i (f.strict gen rank _ (inv_mem f.mz) (inv_ne_zero nz) iz _ small) neg_zero

theorem Rotation.regular (f : Rotation h i) (co : ConstantsIn O)
    (my : mass h∈O) (mz : ShearGd.Z h i∈O) (mi : i∈O) : Z₀ h∈O := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have eq : Z₀ h=ShearGd.Z h i*(mass h-i*realInclusion m.a) := by
    unfold Z₀ K₀ U₀ ShearGd.Z A mass
    field_simp
    linear_combination (realInclusion m.a)^2*f.sq
  rw [eq]
  exact O.toSubring.mul_mem mz (O.toSubring.sub_mem my (O.toSubring.mul_mem mi (co _)))

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
