import LocalTJ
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
namespace CommonTJ
open FaceZ





open Time0s Time0t EndW0r CommonTB
open CommonTF (Clock eps Local)

variable {χ c p w a b f : ℝ} {i : ℂ}

variable {E s z : K}

theorem gain (g : Clock h O E)
    (mz : z∈intrinsic h) (sz : Reduces O z 0) (ns : s≠0) (dz : δ z/s∈O) :
    z/(E*s)∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_contra out
  have nz : z≠0 := fun e => out (by rw [e,zero_div];exact O.zero_mem)
  have nt := mul_ne_zero g.ne ns
  have sm : Reduces O (E*s/z) 0 := by
    rw [small_iff (div_ne_zero nt nz),inv_div]
    exact out
  have t : Reduces O (E*δ z/z) 0 := by
    convert smulW1f sm dz using 1
    field_simp
    ring
  exact nonzeroIW1i (g.strict _ mz nz sz _ t) rfl

theorem memTurn (co : ConstantsIn O) (x : ℂ) : turn x∈O := co x
theorem memReal (co : ConstantsIn O) (x : ℝ) : realInclusion x∈O := co (x:ℂ)

theorem Global.bounds (f : Global h χ c) (n : χ≠0)
    (g : Local h O i (χ:ℂ))
    (rb : Reduces O (mid h χ i) (putConstant g.co (beta p w i))) :
    (mid h χ i-turn (beta p w i))/eps h i∈O ∧ gap h χ c p w i/eps h i^2∈O := by
  let β := beta p w i
  let N := source m χ c p w i
  let E := eps h i
  let z := mid h χ i-turn β
  let J := 2*realInclusion m.a*(realInclusion χ)^2*shift h i
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have mb : mid h χ i∈intrinsic h := by
    have mc : realInclusion χ∈intrinsic h := (intrinsic h).algebraMap_mem _
    exact sub_mem (pow_mem mk 2) (mul_mem mc (shiftMem h i).1)
  have mz : z∈intrinsic h := sub_mem mb ((intrinsic h).algebraMap_mem β)
  have sm : Reduces O z 0 := by
    have q := rb.sub (g.co.specialize (beta p w i))
    rw [sub_self] at q
    exact q
  have ib := as_member rb
  have sum := O.toSubring.add_mem ib (memTurn g.co β)
  have ne := g.clock.ne
  have mJ : J∈O := O.toSubring.mul_mem
    (O.toSubring.mul_mem (O.toSubring.mul_mem (natCast_mem O.toSubring 2) (memReal g.co m.a))
       (O.pow_mem (memReal g.co χ) 2)) (as_member g.rv)
  have kb : ((k h)⁻¹)^2∈O := by
    have h := O.toSubring.mul_mem (as_member g.clock.se) g.ik
    rwa [mul_div_cancel₀ _ ne] at h
  have d0 : realInclusion χ*δ z-turn N=z*(mid h χ i+turn β)+J*((k h)⁻¹)^2 := by
    have dc : δ (turn β)=0 := δ.map_algebraMap _
    unfold z
    rw [map_sub,dc,sub_zero]
    exact f.shifted n g.hi p w
  have dz : δ z/(1:K)∈O := by
    rw [div_one]
    have y := O.toSubring.add_mem (O.toSubring.add_mem
      (O.toSubring.mul_mem (as_member sm) sum) (O.toSubring.mul_mem mJ kb)) (memTurn g.co N)
    rw [←d0,sub_add_cancel] at y
    have u := O.toSubring.mul_mem (memReal g.co χ⁻¹) y
    rwa [map_inv₀,inv_mul_cancel_left₀ ((map_ne_zero _).mpr n)] at u
  have a := gain g.clock mz sm one_ne_zero dz
  rw [mul_one] at a
  refine ⟨a,?_⟩
  have mz2 : gap h χ c p w i∈intrinsic h := by
    have mc : realInclusion χ∈intrinsic h := (intrinsic h).algebraMap_mem _
    exact sub_mem (mul_mem mc mz) (mul_mem ((intrinsic h).algebraMap_mem N) g.clock.me)
  have sz2 : Reduces O (gap h χ c p w i) 0 := by
    have q := (smulW1f sm (memReal g.co χ)).sub (smulW1f g.clock.se (memTurn g.co N))
    rw [mul_comm z,mul_comm (eps h i),sub_zero] at q
    exact q
  have de := O.toSubring.mul_mem (as_member g.clock.se) g.rem
  rw [pow_two,←div_div,mul_div_cancel₀ _ ne] at de
  have dz2 : δ (gap h χ c p w i)/eps h i∈O := by
    have q := O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem a sum)
      (O.toSubring.mul_mem mJ g.ik)) (O.toSubring.mul_mem (memTurn g.co N) de)
    have dn : δ (turn N)=0 := δ.map_algebraMap _
    have dc : δ (realInclusion χ)=0 := δ.map_algebraMap _
    change δ (realInclusion χ*z-turn N*eps h i)/eps h i∈O
    rw [map_sub,Derivation.leibniz,Derivation.leibniz δ (turn N),dc,dn]
    simp only [smul_eq_mul,mul_zero,add_zero]
    have t : realInclusion χ*δ z-turn N*δ (eps h i)=
        z*(mid h χ i+turn β)+J*((k h)⁻¹)^2-turn N*(δ (eps h i)-1) := by
      linear_combination d0
    rw [t]
    convert q using 1
    ring
  rw [pow_two]
  exact gain g.clock mz2 sz2 ne dz2

end CommonTJ
end QSR.Integration.Ord.AxisField.Lower
