import BoundTJ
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

theorem Global.conicAt (f : Global h χ c) (n : χ≠0)
    (g : Local h O i (χ:ℂ))
    (rb : Reduces O (mid h χ i) (putConstant g.co (beta p w i))) :
    phase h χ p w (C0 m χ c p w) (C1 m χ p w)∈O := by
  obtain ⟨mb,md⟩ := f.bounds n g rb
  let D := main h χ p (C0 m χ c p w)
  let L := realInclusion w
  let P := realInclusion (C1 m χ p w)
  let v := turn i*(L*U₀ h+P)
  let E := eps h i
  have ne : E≠0 := g.clock.ne
  have ie : E∈O := as_member g.clock.se
  have np : P∈O := memReal g.co _
  have nl : L∈O := memReal g.co _
  have two : (2:K)∈O := natCast_mem O.toSubring 2
  have a : (D-v)/E∈O := by
    have t := O.toSubring.mul_mem two
      (O.toSubring.add_mem (O.toSubring.mul_mem (as_member rb) mb) md)
    unfold D v P L E
    rw [f.expand n g.hi g.nz p w]
    convert t using 1
    ring
  have b : E*v∈O := by
    have e : E*U₀ h∈O := as_member g.ru
    have t := O.toSubring.mul_mem (memTurn g.co i)
      (O.toSubring.add_mem (O.toSubring.mul_mem nl e) (O.toSubring.mul_mem ie np))
    unfold v
    convert t using 1
    ring
  have d : E*(D+v)∈O := by
    have y := O.toSubring.mul_mem ie a
    rw [mul_div_cancel₀ _ ne] at y
    convert O.toSubring.add_mem (O.toSubring.mul_mem ie y) (O.toSubring.mul_mem two b) using 1
    ring
  have t := O.toSubring.sub_mem (O.toSubring.mul_mem a d) (O.pow_mem np 2)
  rw [←mul_assoc,div_mul_cancel₀ _ ne] at t
  change D^2+L^2*U₀ h^2+2*L*P*U₀ h∈O
  convert t using 1
  unfold v
  have z := CommonTB.root (algebraMap ℂ K) g.hi
  change turn i^2= -1 at z
  linear_combination (L*U₀ h+P)^2*z

theorem invariant (h : Ready u m) (χ p w a b : ℝ) :
    conjugateK (phase h χ p w a b) = phase h χ p w a b := by
  have rk : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k m) (fun _ => rfl)
  simp only [phase,main,map_add,map_sub,map_mul,map_pow,map_ofNat,conjugateK_delta,
    U₀,rk,conjR0h]

theorem finitePhase {h : Ready u m} (co : ConstantsIn O) (ik : k h∈O)
    (iu : δ (U₀ h)∈O) (χ p w a b : ℝ) :
    phase h χ p w a b∈O := by
  have two : (2:K)∈O := natCast_mem O.toSubring 2
  have u : U₀ h∈O := O.pow_mem ik 2
  have d : main h χ p a∈O := O.toSubring.sub_mem
    (O.toSubring.sub_mem (O.toSubring.add_mem (O.toSubring.mul_mem (memReal co χ) iu)
      (O.pow_mem u 2)) (O.toSubring.mul_mem (O.toSubring.mul_mem two (memReal co p)) u))
      (memReal co a)
  exact O.toSubring.add_mem (O.toSubring.add_mem (O.pow_mem d 2)
    (O.toSubring.mul_mem (O.pow_mem (memReal co w) 2) (O.pow_mem u 2)))
    (O.toSubring.mul_mem (O.toSubring.mul_mem
      (O.toSubring.mul_mem two (memReal co w)) (memReal co b)) u)

end CommonTJ
end QSR.Integration.Ord.AxisField.Lower
