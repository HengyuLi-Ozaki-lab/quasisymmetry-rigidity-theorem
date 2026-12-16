import MemPW0l
import FoundW0l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1900000000
set_option maxRecDepth 300000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {R : ResidueField O}

theorem mainPW0l (r : Remaining) (rows : FieldRows h r)
    (g : PeakDataW0l h O η R) (co : ConstantsIn O) {C : ℂ}
    (sq : C^2 = -4*(m.a:ℂ)^2)
    (mL : offsetW1j h C∈intrinsic h) (tiny : Reduces O (η*offsetW1j h C) 0)
    {μ : K} {Z T Q D : ResidueField O} (sμ : Reduces O (η*μ) 0)
    (dj0 : Reduces O (μ*offsetW1j h C) Z)
    (dj1 : Reduces O (μ*(η*δ (offsetW1j h C))) T)
    (dj2 : Reduces O (μ*(η^2*δ (δ (offsetW1j h C)))) Q)
    (dD : Reduces O (μ*(η*k h^2)) D) :
    let a := putConstant co (m.a:ℂ)
    let A := putConstant co C
    let K₀ := putConstant co (coefficientW0l m r)
    A*(R+1)*(-6*R*(R+2)*Z - 2*(R+4)*T + 4*Q) - R*D*(R*K₀+8*a^2)=0 := by
  dsimp only [coefficientW0l]
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  letI : CharZero (ResidueField O) := co.characteristic
  let a := realInclusion m.a
  let A := algebraMap ℂ K C
  let L := offsetW1j h C
  let t := (k h)⁻¹
  have rel : A^2 = -4*a^2 := by
    change (algebraMap ℂ K C)^2 = -4*(algebraMap ℂ K (m.a:ℂ))^2
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
  obtain ⟨l1,l2,l3⟩ := dOffsetW1j h C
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
  have van := shiftPW0l a (q68 h) (realInclusion m.lam) (W h)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (k h) t (X h) (δ (X h)) (δ (δ (X h))) 
      L (δ L) (δ (δ L)) A η μ rel
  dsimp only at van
  rw [v0,p0,q0,exactW1i h r rows,mul_zero] at van
  have da : Reduces O a _ := co.specialize (m.a:ℂ)
  have dc : Reduces O (q68 h) _ := da.mul (co.specialize (m.b:ℂ))
  have dl : Reduces O (realInclusion m.lam) _ := co.specialize (m.lam:ℂ)
  have dp6 : Reduces O (realInclusion (r.p₂ 0)) _ := co.specialize (r.p₂ 0:ℂ)
  have dp8 : Reduces O (realInclusion (r.p₂ 2)) _ := co.specialize (r.p₂ 2:ℂ)
  have dC : Reduces O A _ := co.specialize C
  have de := g.te
  have dt := g.st
  have dZ := tiny
  have dB := g.bw
  have dX : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
  obtain ⟨dE,dF⟩ := xjetsW1i h g.still g.me g.ne g.one g.de
  have dG := xthirdW0l g.toClockW0j
  have dp : Reduces O (η*δ η/η) (-R) := by rw [mul_div_cancel_left₀ _ g.ne];exact g.de
  obtain ⟨dM,dJ⟩ := jet2W1i h g.still g.me g.ne g.me g.ne mL g.de dp dZ
  rw [mul_zero,mul_assoc] at dM dJ
  have re (v : ℝ) : realInclusion v∈O := co (v:ℂ)
  have err1 := smulW1f sμ (memrestP1W0l
    (as_member da) (as_member dc) (as_member dl) (re r.K₀) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (as_member dt) (as_member dC) (as_member de) (as_member dB) (as_member dX) (as_member dZ) (as_member dM))
  have err2 := smulW1f g.te (memrestP2W0l
    (as_member da) (as_member dc) (as_member dl) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (as_member dt) (as_member dC) (as_member de) (as_member dB) (as_member dX) (as_member dE) (as_member dZ) (as_member dM) (as_member dj0) (as_member dj1) (as_member dD))
  have err3 := smulW1f dZ (memrestP3W0l
    (as_member dB) (as_member dX) (as_member dj0))
  have err4 := smulW1f dM (memrestP4W0l
    (as_member dB) (as_member dX) (as_member dj0) (as_member dj1))
  have err5 := smulW1f dJ (memrestP5W0l
    (as_member dj0))
  have c2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have c4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have c6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have c8 : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have c10 : Reduces O 10 10 := by simpa only [map_ofNat] using co.specialize (10:ℂ)
  have c12 : Reduces O 12 12 := by simpa only [map_ofNat] using co.specialize (12:ℂ)
  have c16 : Reduces O 16 16 := by simpa only [map_ofNat] using co.specialize (16:ℂ)
  have c18 : Reduces O 18 18 := by simpa only [map_ofNat] using co.specialize (18:ℂ)
  have face := ((((((((((((((((((((c6.mul (dB.pow 3)).mul dC).mul dj0).sub ((((c16.mul (dB.pow 2)).mul dC).mul dX).mul dj0)).sub (((c2.mul (dB.pow 2)).mul dC).mul dj1)).sub ((((c4.mul (dB.pow 2)).mul dD).mul (da.pow 2)).mul dp6)).sub (((c4.mul (dB.pow 2)).mul dD).mul (da.pow 2))).add (((((dB.pow 2).mul dD).mul da).mul dc).mul dl)).add ((((c2.mul (dB.pow 2)).mul dD).mul dc).mul dp8)).add ((((c10.mul dB).mul dC).mul dE).mul dj0)).add ((((c4.mul dB).mul dC).mul (dX.pow 2)).mul dj0)).add ((((c18.mul dB).mul dC).mul dX).mul dj1)).sub (((c4.mul dB).mul dC).mul dj2)).add ((((c12.mul dB).mul dD).mul dX).mul (da.pow 2))).sub ((((c8.mul dC).mul dE).mul dX).mul dj0)).add (((c8.mul dC).mul dE).mul dj1)).add (((c4.mul dC).mul dF).mul dj0)).sub (((c8.mul dC).mul (dX.pow 2)).mul dj1)).add (((c4.mul dC).mul dX).mul dj2)).add (((c4.mul dD).mul dE).mul (da.pow 2)))
  have val := (((((face.add err1).add err2).add err3).add err4).add err5)
  rw [←van] at val
  linear_combination val.unique (Reduces.zero O)

end QSR.Integration.Ord.AxisField.Lower
