import HeadTM
import FlowTM
import BandTM
import GateTM
import LastTM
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
namespace CommonTM
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

theorem tiny_quotient (se : Reduces O E 0) (ne : E≠0)
    {j : ℕ} (hj : 0<j) (v : x/E^j∈O) : Reduces O x 0 := by
  have b := se.pow j
  rw [zero_pow hj.ne'] at b
  have g := smulW1f b v
  rwa [mul_div_cancel₀ _ (pow_ne_zero j ne)] at g

theorem trim (se : Reduces O E 0) (ne : E≠0) (co : ConstantsIn O)
    {j : ℕ} {c : ℂ} {x y : K} (vx : x∈O) (vy : y∈O)
    (q : (turn c+E^2*x+E^(2+j)*y)/E^(2+j)∈O) :
    x/E^j∈O := by
  have c1 : turn c/E^2∈O := by
    have u := O.toSubring.mul_mem (O.toSubring.sub_mem q vy) (O.pow_mem (as_member se) j)
    convert O.toSubring.sub_mem u vx using 1
    rw [pow_add]
    field_simp
    ring
  have z := (co.specialize c).unique (tiny_quotient se ne (by decide : 0<2) c1)
  have k : c=0 := (map_eq_zero _).mp z
  rw [k,turn,map_zero,zero_add] at q
  convert O.toSubring.sub_mem q vy using 1
  rw [pow_add]
  field_simp
  ring

theorem Site.bounds (s : Site h r O χ) (rows : FieldRows h r) :
    ∀ i, secondSlots h r χ i∈O :=
  slotbound s (s.low rows).2 (s.allX (s.low rows).1)

theorem Site.gate (s : Site h r O χ) (rows : FieldRows h r) :
    valGate (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) (realInclusion (r.m₂ 2)) (realInclusion (r.f₃ 2)) (turn χ) (rawT h 0) (rawT h 1) (rawT h 2) (rawT h 3)/eps h^2∈O := by
  have n := s.clock.ne
  have rem := measuredH s.spot n r rows
  have z := congrArg ((algebraMap ℂ K).comp Complex.ofRealHom) s.rel
  simp only [map_mul,map_sub,map_ofNat,map_zero] at z
  have v : eqRel.read (secondSlots h r χ)=0 := by
    rw [actualRel,valRel]
    exact mul_eq_zero.mpr (Or.inr z)
  rw [actualPackGate s,v,mul_zero,add_zero,actualGate] at rem
  have t := member (s.bounds rows) eqTailGate
  convert O.toSubring.sub_mem rem t using 1
  field_simp
  ring

theorem Site.band (s : Site h r O χ) (rows : FieldRows h r) :
    valBand (corrU h χ) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) (turn χ) (corrX h 0) (corrX h 1) (corrX h 2) (rawT h 0) (rawT h 1) (rawT h 2)/eps h^2∈O := by
  have n := s.clock.ne
  have rem := measuredR s.spot n r rows
  have z : eqOriginBand.read (secondSlots h r χ)=turn (valOriginBand (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) ((r.p₂ 0):ℂ) ((r.p₂ 2):ℂ) χ) := by
    rw [actualOriginBand]
    unfold valOriginBand turn
    simp only [map_zero,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
    rfl
  rw [actualPackBand s,z] at rem
  have w := trim (j:=2) s.clock.se n s.co (member (s.bounds rows) eqBand)
    (member (s.bounds rows) eqTailBand) rem
  rwa [actualBand] at w

theorem Site.last (s : Site h r O χ) (rows : FieldRows h r) :
    Reduces O (eqLast.read (secondSlots h r χ)) 0 := by
  have n := s.clock.ne
  have rem := measuredF s.spot n r rows
  have z : eqOriginLast.read (secondSlots h r χ)=turn (valOriginLast (m.a:ℂ) (m.b:ℂ) (m.lam:ℂ) (r.K₀:ℂ) ((r.p₂ 0):ℂ) ((r.p₂ 2):ℂ) ((r.m₂ 0):ℂ) ((r.m₂ 2):ℂ) ((r.f₃ 0):ℂ) ((r.f₃ 2):ℂ) χ) := by
    rw [actualOriginLast]
    unfold valOriginLast turn
    simp only [map_zero,map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
    rfl
  rw [actualPackLast s,z] at rem
  have w := trim (j:=1) s.clock.se n s.co (member (s.bounds rows) eqLast)
    (member (s.bounds rows) eqTailLast) rem
  exact tiny_quotient s.clock.se n (by decide : 0<1) w

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
