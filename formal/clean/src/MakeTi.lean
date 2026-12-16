import RateTi
import ProjectTi
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi
open QSR.Target QSR.LocalJet Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b c : ℂ}
open FastGe Normal0as
variable {z x : K}
variable {j : ℕ} {a d t : ResidueField O}

theorem vanish (g : Clock (intrinsic h) O s D) (p : LinearRead h O s z D ν)
    (n0 : ν≠0) (n1 : ν≠1) (n2 : ν≠2) :
    p.read (s^2)=0 ∧ p.read 1=0 ∧ p.read s=0 := by
  have a := p.kill (one_mem _)
  rw [show D 1=0 by simpa only [map_one] using D.map_algebraMap (1:ℂ), mul_zero,map_zero] at a
  have b := p.kill g.ms
  rw [g.ds,mul_one] at b
  have c := p.kill (pow_mem g.ms 2)
  rw [sq,Derivation.leibniz,g.ds,smul_eq_mul,mul_one,mul_add,map_add] at c
  refine ⟨?_,(mul_eq_zero.mp a.symm).resolve_left n0,?_⟩
  · apply (mul_eq_zero.mp (show (ν-2)*p.read (s^2)=0 by rw [sq];linear_combination -c)).resolve_left
    exact sub_ne_zero.mpr n2
  · apply (mul_eq_zero.mp (show (ν-1)*p.read s=0 by linear_combination -b)).resolve_left
    exact sub_ne_zero.mpr n1

theorem oneReader (p : Probe (intrinsic h) O s D 1 z t)
    (eq : t=3/5) : Nonempty (Reader h O s (s*z) D (3/5) (6/5) 0 1) := by
  subst t
  letI : CharZero (ResidueField O) := p.co.characteristic
  let t : ResidueField O := 3/5
  let α := s*z
  have ms := p.ms
  have ma : α∈intrinsic h := mul_mem ms p.mz
  have na : α≠0 := mul_ne_zero p.ns p.nz
  have rate : Reduces O (s*D α/α) t := by simpa only [pow_one] using alphaRate p
  have r := drop_of_pos p.toClock ma na rate p.good
  have v : Reduces O (s/α) 0 := by
    convert p.small O.one_mem using 1
    dsimp [α];field_simp [p.ns,p.nz]
  have m := mulRate na na rate rate
  have rm : Reduces O (s*D (α^2)/α^2) (putConstant p.co (6/5)) := by
    rw [sq]
    convert m using 1
    norm_num [t,map_ofNat]
  obtain ⟨e⟩ := extract p.toClock (pow_mem ma 2) (pow_ne_zero _ na) rm
  obtain ⟨v2,v0,v1⟩ := vanish p.toClock e (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p.toClock,ma,r,na,?_,?_,e.read,?_,e.kill,?_,e.norm,v2,v0,v1⟩
  · convert rate using 1
    norm_num [t,map_ofNat]
  · convert smulW1f v (show s∈O from p.time 0) using 1
    ring
  · rintro x hx y (ey|ey) <;> subst y
    · apply e.tiny
      convert smulW1f hx (Fast.as_member v) using 1
      dsimp [α];ring
    · apply e.tiny
      convert hx using 1
      dsimp [α]
      field_simp [p.ns,p.nz];ring
  · apply e.tiny
    convert v using 1
    dsimp [α]
    field_simp [p.ns,p.nz];ring

theorem twoReader (p : Probe (intrinsic h) O s D 2 z t)
    (eq : t=3/2) : Nonempty (Reader h O s (s^2*z) D (3/2) (5/2) 1 0) := by
  subst t
  letI : CharZero (ResidueField O) := p.co.characteristic
  let t : ResidueField O := 3/2
  let α := s^2*z
  have ma : α∈intrinsic h := mul_mem (pow_mem p.ms 2) p.mz
  have na : α≠0 := mul_ne_zero (pow_ne_zero _ p.ns) p.nz
  have ns := p.ns
  have rate : Reduces O (s*D α/α) t := alphaRate p
  have r := drop_of_pos p.toClock ma na rate p.good
  have v : Reduces O (α/s) 0 := by
    apply drop_of_pos p.toClock (div_mem ma p.ms) (div_ne_zero na ns)
      (divRate na ns rate (baseRate p.toClock))
    exact ⟨1/2,by norm_num,by norm_num [t]⟩
  have rm : Reduces O (s*D (s*α)/(s*α)) (putConstant p.co (5/2)) := by
    convert mulRate ns na (baseRate p.toClock) rate using 1
    norm_num [t,map_ofNat]
  obtain ⟨e⟩ := extract p.toClock (mul_mem p.ms ma) (mul_ne_zero ns na) rm
  obtain ⟨v2,v0,v1⟩ := vanish p.toClock e (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p.toClock,ma,r,na,?_,?_,e.read,?_,e.kill,e.norm,?_,v2,v0,v1⟩
  · convert rate using 1
    norm_num [t,map_ofNat]
  · convert p.small O.one_mem using 1
    dsimp [α];field_simp [p.nz]
  · rintro x hx y (ey|ey) <;> subst y
    · apply e.tiny
      convert hx using 1
      dsimp [α]
      field_simp [p.ns,p.nz];ring
    · apply e.tiny
      convert smulW1f hx (Fast.as_member v) using 1
      dsimp [α]
      field_simp [p.ns,p.nz];ring
  · apply e.tiny
    convert v using 1
    dsimp [α]
    field_simp [p.ns,p.nz];ring

end QSR.Integration.Ord.AxisField.Lower.ReadingTi
