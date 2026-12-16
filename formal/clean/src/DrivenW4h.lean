import LowW4h
import OrderW4h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Face4h
open Drift4d

variable {O : ValuationSubring K} {σ : ℕ → K} {r : K}
variable {M : IntermediateField ℂ K}

theorem marked (c : Base139 O σ) (h : Bound140 O σ (σ 9))
    (a : Limits140 O σ) : Marked O (σ 9) (chart σ) := by
  obtain ⟨x,z,p,_⟩ := shifted c a
  exact ⟨fun j => member131 c.mem _,h.ha,x,z,p⟩

structure Law (O : ValuationSubring K) (A r s : K) (τ : ℕ → K) : Prop where
  pts : Marked O A τ
  scale : s ∈ O
  sq : τ 0^2 = -1
  start : At O A 3 (lowF.eval τ)
  flow1 : ∀ j, j < 16 → At O A 3 (s*Drift4d.D r (τ j)-(flow j).eval τ)

theorem readCube (c : Base139 O σ) {q f err : Form65}
    (z : exact133 (cube q f err)=true)
    (m : At O (σ 9) 3 (err.eval σ)) :
    At O (σ 9) 3 (b.eval σ*q.eval σ-f.eval (chart σ)) := by
  have h := exact_spec133 c.sq _ z
  rw [cube,read_sub,read_sub] at h
  have k := sub_eq_zero.mp h
  change b.eval σ*q.eval σ-(useForm back f).eval σ=err.eval σ at k
  rw [used] at k
  change At _ _ _ (b.eval σ*q.eval σ-f.eval (fun j => (back j).eval σ))
  rwa [k]

theorem measuredLaw (c : Base139 O σ) (h : Bound140 O σ (σ 9)) (a : Limits140 O σ)
    (law : ∀ j, j < 16 → r*δ (σ j)=(drive131 j).eval σ)
    (field : Drift4d.Field r (σ 13) (xi.eval σ) (zc.eval σ) (pc.eval σ) (corrX.eval σ)
      (corrZ.eval σ) (corrP.eval σ) (corrF.eval σ))
    (errO : At O (σ 9) 3 (b.eval σ*obs.eval σ-lowF.eval (chart σ)))
    (errX : At O (σ 9) 3 (b.eval σ*velX.eval σ-lowX.eval (chart σ)))
    (errZ : At O (σ 9) 3 (b.eval σ*velZ.eval σ-lowZ.eval (chart σ)))
    (errP : At O (σ 9) 3 (b.eval σ*velP.eval σ-lowP.eval (chart σ)))
    (errE : At O (σ 9) 3 (b.eval σ*(diff131 drive131 e).eval σ-lowE.eval (chart σ)))
    (errA : At O (σ 9) 3 (b.eval σ*(drive131 9).eval σ-lowA.eval (chart σ)))
    (errD : At O (σ 9) 3 (b.eval σ*(drive131 10).eval σ-lowD.eval (chart σ)))
    (errW : At O (σ 9) 3 (b.eval σ*(drive131 11).eval σ-lowW.eval (chart σ))) :
    Law O (σ 9) r (b.eval σ) (chart σ) := by
  obtain ⟨vx,vz,vp,o⟩ := read_axis σ
  have ob : obs.eval σ = 0 := by rw [o];linear_combination -field.obs
  rw [ob,mul_zero] at errO
  have f0 := (At.zero O (σ 9) 3).sub errO
  rw [sub_sub_cancel] at f0
  refine ⟨marked c h a,member131 c.mem _,c.sq,f0,?_⟩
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
  · exact (show At O (σ 9) 3 (b.eval σ*Drift4d.D r (σ 0)-(((0:ℤ):K))) from by
      change At _ _ _ (b.eval σ*(r*δ (σ 0))-_)
      rw [law 0 (by decide)]
      change At _ _ _ (_*((0:ℤ):K)-_)
      rw [Int.cast_zero,mul_zero,sub_zero];exact At.zero _ _ _)
  · change At _ _ _ (_*Drift4d.D r (((1:ℤ):K))-((0:ℤ):K))
    rw [Derivation.map_intCast,Int.cast_zero,mul_zero,sub_zero]
    exact At.zero _ _ _
  · change At _ _ _ (b.eval σ*(r*δ (σ 2))-((0:ℤ):K))
    rw [law 2 (by decide)]
    change At _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact At.zero _ _ _
  · change At _ _ _ (b.eval σ*(r*δ (σ 3))-((0:ℤ):K))
    rw [law 3 (by decide)]
    change At _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact At.zero _ _ _
  · change At _ _ _ (b.eval σ*(r*δ (σ 4))-((0:ℤ):K))
    rw [law 4 (by decide)]
    change At _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact At.zero _ _ _
  · change At _ _ _ (b.eval σ*(r*δ (σ 5))-((0:ℤ):K))
    rw [law 5 (by decide)]
    change At _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact At.zero _ _ _
  · change At _ _ _ (b.eval σ*(r*δ (σ 6))-((0:ℤ):K))
    rw [law 6 (by decide)]
    change At _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact At.zero _ _ _
  · change At _ _ _ (b.eval σ*(r*δ (σ 7))-((0:ℤ):K))
    rw [law 7 (by decide)]
    change At _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact At.zero _ _ _
  · change At _ _ _ (b.eval σ*(r*δ (σ 8))-((0:ℤ):K))
    rw [law 8 (by decide)]
    change At _ _ _ (_*((0:ℤ):K)-_)
    rw [Int.cast_zero,mul_zero,sub_zero];exact At.zero _ _ _
  · exact errA
  · exact errD
  · exact errW
  · exact errX
  · exact errE
  · exact errZ
  · exact errP

end Face4h
end QSR.Integration.Ord.AxisField.Lower

