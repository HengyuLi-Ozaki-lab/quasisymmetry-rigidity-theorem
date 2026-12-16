import MemPW1j
import JetsW1j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {R : ResidueField O}

theorem mainPW1j (r : Remaining) (rows : FieldRows h r)
    (g : MovingW1i h O η R) (co : ConstantsIn O) {C : ℂ}
    (sq : C^2 = -4*(m.a:ℂ)^2)
    (mL : offsetW1j h C∈intrinsic h) (tiny : Reduces O (η*offsetW1j h C) 0)
    {μ : K} {Z T Q D : ResidueField O} (sμ : Reduces O (η*μ) 0)
    (vz : Reduces O (μ*offsetW1j h C) Z)
    (vt : Reduces O (μ*(η*δ (offsetW1j h C))) T)
    (vq : Reduces O (μ*(η^2*δ (δ (offsetW1j h C)))) Q)
    (vd : Reduces O (μ*(η*k h^2)) D) :
    putConstant co C*((2*R^2-2*R)*Z+2*(R-1)*T+Q)+R*(putConstant co (m.a:ℂ))^2*D=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := realInclusion m.a
  let A := algebraMap ℂ K C
  let L := offsetW1j h C
  let t := (k h)⁻¹
  have rel : A^2 = -4*a^2 := by
    change (algebraMap ℂ K C)^2 = -4*(algebraMap ℂ K (m.a:ℂ))^2
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
  obtain ⟨l1,l2,_⟩ := dOffsetW1j h C
  have v0 : L+A*(X h-W h)+a^2*t^2 = V76 h := by unfold L offsetW1j; dsimp [a,A,t];ring
  have p0 : δ L+A*(δ (X h)-w1J (q68 h) (W h) t (V76 h))-2*a^2*X h*t^2 = δ (V76 h) := by
    unfold L
    rw [l1]
    dsimp only [a,A,t];ring
  have q0 : δ (δ L)+A*(δ (δ (X h))-w2J (q68 h) (W h) t (X h) (V76 h) (δ (V76 h)))+
      a^2*(4*X h^2-2*δ (X h))*t^2 = δ (δ (V76 h)) := by
    unfold L
    rw [l2]
    dsimp only [a,A,t];ring
  have van := shiftPW1j a (q68 h) (realInclusion m.lam) (W h)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (k h) t (X h) (δ (X h)) (δ (δ (X h))) L (δ L) (δ (δ L)) A η μ rel
  dsimp only at van
  rw [v0,p0,q0,exactW1i h r rows,mul_zero] at van
  have mw : W h∈FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  have hw := g.base _ mw
  have me := as_member g.te
  have ct : q68 h∈O := O.toSubring.mul_mem (co _) (co _)
  have real (s : ℝ) : realInclusion s∈O := co (s:ℂ)
  have hx : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  obtain ⟨d,f⟩ := xjetsW1i h g.still g.me g.ne g.one g.de
  have du := jetW1i h g.still g.me g.ne mL (show Reduces O (η*δ η/η) (-R) by
    rw [mul_div_cancel_left₀ _ g.ne];exact g.de) tiny
  rw [mul_zero,mul_assoc] at du
  have err0 := smulW1f sμ (memPW1j0 (real m.a) ct (real m.lam) hw (real r.K₀)
    (real (r.p₂ 0)) (real (r.p₂ 1)) (real (r.p₂ 2)) (as_member g.st) (co C) me (as_member hx))
  have err1 := smulW1f g.te (memPW1j1 (real m.a) ct (real m.lam) hw
    (real (r.p₂ 0)) (real (r.p₂ 1)) (real (r.p₂ 2)) (as_member g.st) (co C) me (as_member hx)
    (as_member d) (as_member vz) (as_member vt) (as_member vq) (as_member vd))
  have err2 := smulW1f tiny (memPW1j2 (real m.a) ct (real m.lam) hw (as_member g.st)
    (co C) me (as_member hx) (as_member vz) (as_member vt) (as_member vq) (as_member tiny))
  have err3 := smulW1f du (memPW1j3 (as_member vt))
  have err := saddW1f (saddW1f (saddW1f err0 err1) err2) err3
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize (m.a:ℂ)
  have fac := (((f.sub ((two.mul d).mul hx)).mul vz).add
    ((two.mul (d.sub (hx.pow 2))).mul vt)).add (hx.mul vq)
  have v := ((((four.mul (co.specialize C)).mul fac).add
    (((four.mul d).mul (ra.pow 2)).mul vd))).add err
  rw [←van] at v
  linear_combination v.unique (Reduces.zero O)/4

end QSR.Integration.Ord.AxisField.Lower
