import Choose0ai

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

theorem Locus.moving {m₀ : ℕ} {α : Fin m₀ → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (f : Locus h O e i ι 0 J d v)
    (eq : e*X h= -1) : J≠0 := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have pole := (small_iff nk).mp f.hk
  have inc0 (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : z ∈ O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact f.co c
  have de (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : Reduces O (e * δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have fin := pole_finiteW0 gen rank f.co (inv_mem mk) pole
  have dt : Reduces O (e*δ ((k h)⁻¹)⁻¹/((k h)⁻¹)⁻¹) (-1) := by
    rw [inv_inv,mul_div_assoc,show δ (k h)/k h=X h from rfl,eq]
    exact (Reduces.one O).neg
  have re : Reduces O (e*δ e/e) (-J) := by rw [mul_div_cancel_left₀ _ f.ne];exact f.re
  have pos := posIW1i (strictSlopeW1i (D:=δ) fin.1 fin.2.1 inc0
    (inv_ne_zero (inv_ne_zero nk)) (by rw [inv_inv];exact f.hk) rfl de f.lg f.still dt
    f.me f.ne f.te re)
  rw [neg_neg] at pos
  exact nonzeroIW1i pos

theorem Locus.adjust (f : Locus h O e i ι 0 J d v) (nj : J≠0) :
    ∃ w, Locus h O w i ι 0 1 (d/J) (v/J) := by
  letI : CharZero (ResidueField O) := f.co.characteristic
  let t := δ e
  have nd : -J≠0 := neg_ne_zero.mpr nj
  have dt : Reduces O t (-J) := f.re
  have nt : t≠0 := by intro q;rw [q] at dt;exact nd (dt.unique (Reduces.zero O))
  have mt : t∈intrinsic h := intrinsic_stable h _ f.me
  have lit : t⁻¹∈O := by
    have u := as_member ((Reduces.one O).div dt nd)
    rwa [one_div] at u
  let w := -(e/t)
  have ne := f.ne
  have mw : w∈intrinsic h := neg_mem (div_mem f.me mt)
  have nw : w≠0 := neg_ne_zero.mpr (div_ne_zero ne nt)
  have tw : Reduces O w 0 := by simpa only [zero_div,neg_zero] using (f.te.div dt nd).neg
  have lg : LogW1e h O w := by
    intro s ms
    convert O.toSubring.mul_mem (f.lg s ms) (O.toSubring.neg_mem lit) using 1
    unfold w
    ring
  have all : Still75 h O w := by
    intro s ms h0
    convert smulW1f (f.still _ ms h0) (O.toSubring.neg_mem lit) using 1
    unfold w
    ring
  have re : Reduces O (δ w) (-1) := by
    have v1 := (all _ mt (as_member dt)).div dt nd
    have z : δ w= -1-w*δ t/t := by
      rw [show w= -(e/t) from rfl,map_neg,div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,show δ e=t from rfl]
      field_simp
      ring
    rw [z]
    simpa only [zero_div,sub_zero] using (Reduces.one O).neg.sub v1
  have rx : Reduces O (w*X h) (-(d/J/2)) := by
    convert (f.rx.div dt nd).neg using 1
    · unfold w;ring
    · ring
  have rz : Reduces O (w*ShearGd.Z h i) (-(v/J)) := by
    convert (f.rz.div dt nd).neg using 1
    · unfold w;ring
    · ring
  have bk : Reduces O (k h^2/w) 0 := by
    convert smulW1f f.bk (as_member dt.neg) using 1
    unfold w
    rw [div_neg,div_div_eq_mul_div]
    ring
  exact ⟨w,f.toRotation,f.co,f.hk,mw,nw,tw,lg,all,f.ri,re,rx,rz,bk⟩

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
