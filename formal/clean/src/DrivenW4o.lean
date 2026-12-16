import TestW4o
import RawCheckW4o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000
namespace Face4o
open Drift4d Spectrum4j
open Face4m (raw Fil Marks enough outside localTag permitted before afterMap)
open Face4h (b e used chart cube useForm check3 candidate shift mdq mdj alpha beta m0 m1 m2 chartE)

variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {R : Subring K}
variable {σ τ : ℕ → K} {r s A d E x y z : K} {i j k l : ℕ}

theorem approximate {q : K} {T : ℕ → Form65}
    (mem : ∀ j, j<16 → σ j ∈ R) (law : ∀ i, i < 16 → Fil R A d 3 3 (q*Drift4d.D r (σ i)-(T i).eval σ))
    (f : Form65) (ok : good131 f = true) :
    Fil R A d 3 3 (q*Drift4d.D r (f.eval σ) - (diff131 T f).eval σ) := by
  induction f with
  | lit n =>
    change Fil _ _ _ _ _ (q*Drift4d.D r (n:K)-((0:ℤ):K))
    rw [Derivation.map_intCast,mul_zero,Int.cast_zero,sub_zero]
    exact Fil.zero _ _ _ _ _
  | atom i =>
    change decide (i < 16) = true at ok
    exact law i (of_decide_eq_true ok)
  | add x y hx hy =>
    change (good131 x && good131 y)=true at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    change Fil _ _ _ _ _ (q*Drift4d.D r (x.eval σ+y.eval σ)-((diff131 T x).eval σ+(diff131 T y).eval σ))
    convert (hx a).add (hy b) using 1
    rw [map_add]
    ring
  | mul x y hx hy =>
    change (good131 x && good131 y)=true at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    change Fil _ _ _ _ _ (q*Drift4d.D r (x.eval σ*y.eval σ)-
      ((diff131 T x).eval σ*y.eval σ+x.eval σ*(diff131 T y).eval σ))
    convert ((hx a).right (permitted mem y b)).add ((hy b).mul (permitted mem x a)) using 1
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring


theorem filterClosed (_s₀ : Table O M r σ R) (eq : Rates σ r)
    (cl : ∀ z∈R, r*δ z∈R) (m : Fil R (σ 9) (σ 10) 3 3 x) :
    Fil R (σ 9) (σ 10) 3 3 (r*δ x) := by
  obtain ⟨u,mu,rfl⟩ := m
  refine ⟨r*δ u - 3*u, R.sub_mem (cl u mu)
    (R.mul_mem (by exact_mod_cast natCast_mem R 3) mu), ?_⟩
  simp only [pow_succ,pow_zero,one_mul,Derivation.leibniz,smul_eq_mul]
  linear_combination 3 * σ 9^2 * σ 10^3 * u * eq.a + 3 * σ 9^3 * σ 10^2 * u * eq.d

structure Rule (R : Subring K) (A d r s : K) (τ : ℕ → K) : Prop where
  pts : Marks R A d τ localTag
  scale : s ∈ R
  sq : τ 0^2 = -1
  start : Fil R A d 3 3 (loF.eval τ)
  law : ∀ j, j < 16 → Fil R A d 3 3 (s*Drift4d.D r (τ j)-(speeds j).eval τ)

theorem readCube (c : Base139 O σ)
    (m : Marks R (σ 9) (σ 10) (fun j => (raw j).eval σ) outside)
    {q f err : Form65} (eq : exact133 (cube q f (useForm raw err))=true)
    (ok : enough outside 3 3 err=true) :
    Fil R (σ 9) (σ 10) 3 3 (b.eval σ*q.eval σ-f.eval (chart σ)) := by
  have h := exact_spec133 c.sq _ eq
  rw [cube,read_sub,read_sub] at h
  have v := sub_eq_zero.mp h
  change b.eval σ*q.eval σ-(useForm Face4h.back f).eval σ=(useForm raw err).eval σ at v
  rw [used,used] at v
  change Fil _ _ _ _ _ (b.eval σ*q.eval σ-f.eval (fun j => (Face4h.back j).eval σ))
  rw [v]
  exact m.check err ok

theorem measuredLaw (c : Base139 O σ) (points : Marks R (σ 9) (σ 10) (chart σ) localTag)
    (scale : b.eval σ∈R)
    (law : ∀ j, j < 16 → r*δ (σ j)=(drive131 j).eval σ)
    (field : Drift4d.Field r (σ 13) (xi.eval σ) (zc.eval σ) (pc.eval σ) (corrX.eval σ)
      (corrZ.eval σ) (corrP.eval σ) (corrF.eval σ))
    (errO : Fil R (σ 9) (σ 10) 3 3 (b.eval σ*obs.eval σ-loF.eval (chart σ)))
    (errX : Fil R (σ 9) (σ 10) 3 3 (b.eval σ*velX.eval σ-loX.eval (chart σ)))
    (errZ : Fil R (σ 9) (σ 10) 3 3 (b.eval σ*velZ.eval σ-loZ.eval (chart σ)))
    (errP : Fil R (σ 9) (σ 10) 3 3 (b.eval σ*velP.eval σ-loP.eval (chart σ)))
    (errE : Fil R (σ 9) (σ 10) 3 3 (b.eval σ*(diff131 drive131 e).eval σ-loE.eval (chart σ)))
    (errA : Fil R (σ 9) (σ 10) 3 3 (b.eval σ*(drive131 9).eval σ-loA.eval (chart σ)))
    (errD : Fil R (σ 9) (σ 10) 3 3 (b.eval σ*(drive131 10).eval σ-loD.eval (chart σ)))
    (errW : Fil R (σ 9) (σ 10) 3 3 (b.eval σ*(drive131 11).eval σ-loW.eval (chart σ))) :
    Rule R (σ 9) (σ 10) r (b.eval σ) (chart σ) := by
  obtain ⟨vx,vz,vp,o⟩ := read_axis σ
  have ob : obs.eval σ = 0 := by rw [o];linear_combination -field.obs
  rw [ob,mul_zero] at errO
  have f0 := (Fil.zero R (σ 9) (σ 10) 3 3).sub errO
  rw [sub_sub_cancel] at f0
  refine ⟨points,scale,c.sq,f0,?_⟩
  have dx := field.dx.trans vx.symm
  have dz := field.dz.trans vz.symm
  have dp := field.dp.trans vp.symm
  have de : Drift4d.D r (e.eval σ)=(diff131 drive131 e).eval σ :=
    diff_spec131 law e (by decide +kernel)
  rw [←dx] at errX
  rw [←dz] at errZ
  rw [←dp] at errP
  rw [←de] at errE
  rw [←law 9 (by decide)] at errA
  rw [←law 10 (by decide)] at errD
  rw [←law 11 (by decide)] at errW
  intro j hj
  interval_cases j
  · exact (show Fil R (σ 9) (σ 10) 3 3 (b.eval σ*Drift4d.D r (σ 0)-(((0:ℤ):K))) from by
      change Fil _ _ _ _ _ (b.eval σ*(r*δ (σ 0))-_)
      rw [law 0 (by decide)]
      change Fil _ _ _ _ _ (_*((0:ℤ):K)-_)
      rw [Int.cast_zero,mul_zero,sub_zero];exact Fil.zero _ _ _ _ _)
  · change Fil _ _ _ _ _ (_*Drift4d.D r (((1:ℤ):K))-((0:ℤ):K))
    rw [Derivation.map_intCast,Int.cast_zero,mul_zero,sub_zero]
    exact Fil.zero _ _ _ _ _
  · change Fil _ _ _ _ _ (b.eval σ*(r*δ (σ 2))-((0:ℤ):K))
    rw [law 2 (by decide)]
    change Fil _ _ _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact Fil.zero _ _ _ _ _
  · change Fil _ _ _ _ _ (b.eval σ*(r*δ (σ 3))-((0:ℤ):K))
    rw [law 3 (by decide)]
    change Fil _ _ _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact Fil.zero _ _ _ _ _
  · change Fil _ _ _ _ _ (b.eval σ*(r*δ (σ 4))-((0:ℤ):K))
    rw [law 4 (by decide)]
    change Fil _ _ _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact Fil.zero _ _ _ _ _
  · change Fil _ _ _ _ _ (b.eval σ*(r*δ (σ 5))-((0:ℤ):K))
    rw [law 5 (by decide)]
    change Fil _ _ _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact Fil.zero _ _ _ _ _
  · change Fil _ _ _ _ _ (b.eval σ*(r*δ (σ 6))-((0:ℤ):K))
    rw [law 6 (by decide)]
    change Fil _ _ _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact Fil.zero _ _ _ _ _
  · change Fil _ _ _ _ _ (b.eval σ*(r*δ (σ 7))-((0:ℤ):K))
    rw [law 7 (by decide)]
    change Fil _ _ _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact Fil.zero _ _ _ _ _
  · change Fil _ _ _ _ _ (b.eval σ*(r*δ (σ 8))-((0:ℤ):K))
    rw [law 8 (by decide)]
    change Fil _ _ _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact Fil.zero _ _ _ _ _
  · exact errA
  · exact errD
  · exact errW
  · exact errX
  · exact errE
  · exact errZ
  · exact errP


theorem obtainRule (c : Base139 O σ) (fr : FixedSlots σ) (sys : Drift4d.System O M r σ)
    (law : ∀ j, j < 16 → r*δ (σ j)=(drive131 j).eval σ) :
    Rule (scaledRing σ) (σ 9) (σ 10) r (b.eval σ) (chart σ) := by
  have t := before c fr sys
  have b₀ : b.eval σ ∈ scaledRing σ :=
    readForm (scaledSlots c fr sys) b (by decide +kernel)
  exact measuredLaw c (afterMap c fr sys) b₀ law sys.1
    (readCube c t okF gradeerrF)
    (readCube c t okX gradeerrX)
    (readCube c t okZ gradeerrZ)
    (readCube c t okP gradeerrP)
    (readCube c t okE gradeerrE)
    (readCube c t okA gradeerrA)
    (readCube c t okD gradeerrD)
    (readCube c t okW gradeerrW)
end Face4o
end QSR.Integration.Ord.AxisField.Lower

