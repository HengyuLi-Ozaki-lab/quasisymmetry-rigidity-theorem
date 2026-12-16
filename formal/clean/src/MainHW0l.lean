import MemHW0l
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

theorem mainHW0l (r : Remaining) (rows : FieldRows h r)
    (g : PeakDataW0l h O η R) (co : ConstantsIn O) {C : ℂ}
    (sq : C^2 = -4*(m.a:ℂ)^2)
    (mL : offsetW1j h C∈intrinsic h) (tiny : Reduces O (η*offsetW1j h C) 0)
    {μ : K} {Z T Q D J: ResidueField O} (sμ : Reduces O (η*μ) 0)
    (dj0 : Reduces O (μ*offsetW1j h C) Z)
    (dj1 : Reduces O (μ*(η*δ (offsetW1j h C))) T)
    (dj2 : Reduces O (μ*(η^2*δ (δ (offsetW1j h C)))) Q)
    (dj3 : Reduces O (μ*(η^3*δ (δ (δ (offsetW1j h C))))) J)
    (dD : Reduces O (μ*(η*k h^2)) D) :
    let a := putConstant co (m.a:ℂ)
    let A := putConstant co C
    let K₀ := putConstant co (coefficientW0l m r)
    (-6)*A*D*(R+1)*(R^2*K₀ - 10*R^2*a^2 - 24*R*a^2 - 16*a^2) +
      24*a^2*(R+1)*(3*R^2*(23*R+14)*Z + R*(R+2)*T - (11*R+4)*Q - 2*J)=0 := by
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
  have r0 : δ (δ (δ L))+A*(δ (δ (δ (X h)))-w3J (q68 h) (W h) t (X h) (δ (X h)) (V76 h)
      (δ (V76 h)) (δ (δ (V76 h))))+a^2*(-8*X h^3+12*X h*δ (X h)-2*δ (δ (X h)))*t^2 =
      δ (δ (δ (V76 h))) := by
    unfold L
    rw [l3]
    dsimp only [a,A,t];ring
  have van := shiftHW0l a (q68 h) (realInclusion m.lam) (W h)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
      (realInclusion (r.m₂ 0)) (realInclusion (r.m₂ 1)) (realInclusion (r.m₂ 2))
      (realInclusion (r.f₃ 0)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 2))
      (realInclusion (r.f₃ 3)) (realInclusion r.n₂)
      (k h) t (X h) (δ (X h)) (δ (δ (X h))) (δ (δ (δ (X h)))) 
      L (δ L) (δ (δ L)) (δ (δ (δ L))) A η μ rel
  dsimp only at van
  rw [v0,p0,q0,r0,exactHW1j_zero h r rows,mul_zero] at van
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
  have err1 := smulW1f sμ (memrestH1W0l
    (as_member da) (as_member dc) (as_member dl) (re r.K₀) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 2)) (re (r.f₃ 2)) (re r.n₂) (as_member dt) (as_member dC) (as_member de) (as_member dB) (as_member dX) (as_member dE) (as_member dZ) (as_member dM) (as_member dJ))
  have err2 := smulW1f g.te (memrestH2W0l
    (as_member da) (as_member dc) (as_member dl) (re r.K₀) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re (r.m₂ 0)) (re (r.m₂ 1)) (re (r.m₂ 2)) (re (r.f₃ 0)) (re (r.f₃ 1)) (re (r.f₃ 2)) (re (r.f₃ 3)) (as_member dt) (as_member dC) (as_member de) (as_member dB) (as_member dX) (as_member dE) (as_member dF) (as_member dZ) (as_member dM) (as_member dJ) (as_member dj0) (as_member dj1) (as_member dj2) (as_member dD))
  have err3 := smulW1f dZ (memrestH3W0l
    (as_member da) (as_member dc) (as_member dl) (re (r.p₂ 0)) (re (r.p₂ 2)) (as_member dC) (as_member dB) (as_member dX) (as_member dE) (as_member dZ) (as_member dM) (as_member dj0) (as_member dD))
  have err4 := smulW1f dM (memrestH4W0l
    (as_member da) (as_member dC) (as_member dB) (as_member dX) (as_member dj0) (as_member dD))
  have err5 := smulW1f dJ (memrestH5W0l
    (as_member da) (as_member dD))
  have c6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have c12 : Reduces O 12 12 := by simpa only [map_ofNat] using co.specialize (12:ℂ)
  have c24 : Reduces O 24 24 := by simpa only [map_ofNat] using co.specialize (24:ℂ)
  have c36 : Reduces O 36 36 := by simpa only [map_ofNat] using co.specialize (36:ℂ)
  have c48 : Reduces O 48 48 := by simpa only [map_ofNat] using co.specialize (48:ℂ)
  have c60 : Reduces O 60 60 := by simpa only [map_ofNat] using co.specialize (60:ℂ)
  have c72 : Reduces O 72 72 := by simpa only [map_ofNat] using co.specialize (72:ℂ)
  have c96 : Reduces O 96 96 := by simpa only [map_ofNat] using co.specialize (96:ℂ)
  have c144 : Reduces O 144 144 := by simpa only [map_ofNat] using co.specialize (144:ℂ)
  have c168 : Reduces O 168 168 := by simpa only [map_ofNat] using co.specialize (168:ℂ)
  have c216 : Reduces O 216 216 := by simpa only [map_ofNat] using co.specialize (216:ℂ)
  have c240 : Reduces O 240 240 := by simpa only [map_ofNat] using co.specialize (240:ℂ)
  have c264 : Reduces O 264 264 := by simpa only [map_ofNat] using co.specialize (264:ℂ)
  have c312 : Reduces O 312 312 := by simpa only [map_ofNat] using co.specialize (312:ℂ)
  have c480 : Reduces O 480 480 := by simpa only [map_ofNat] using co.specialize (480:ℂ)
  have c792 : Reduces O 792 792 := by simpa only [map_ofNat] using co.specialize (792:ℂ)
  have c1152 : Reduces O 1152 1152 := by simpa only [map_ofNat] using co.specialize (1152:ℂ)
  have c1656 : Reduces O 1656 1656 := by simpa only [map_ofNat] using co.specialize (1656:ℂ)
  have face := ((((((((((((((((((((((((((((((((((((c1656.mul (dB.pow 4)).mul (da.pow 2)).mul dj0).add (((((c24.mul (dB.pow 3)).mul dC).mul dD).mul (da.pow 2)).mul dp6)).sub ((((c36.mul (dB.pow 3)).mul dC).mul dD).mul (da.pow 2))).sub ((((((c6.mul (dB.pow 3)).mul dC).mul dD).mul da).mul dc).mul dl)).sub (((((c12.mul (dB.pow 3)).mul dC).mul dD).mul dc).mul dp8)).sub ((((c1152.mul (dB.pow 3)).mul dX).mul (da.pow 2)).mul dj0)).sub (((c24.mul (dB.pow 3)).mul (da.pow 2)).mul dj1)).sub ((((((c24.mul (dB.pow 2)).mul dC).mul dD).mul dX).mul (da.pow 2)).mul dp6)).add (((((c144.mul (dB.pow 2)).mul dC).mul dD).mul dX).mul (da.pow 2))).add (((((((c6.mul (dB.pow 2)).mul dC).mul dD).mul dX).mul da).mul dc).mul dl)).add ((((((c12.mul (dB.pow 2)).mul dC).mul dD).mul dX).mul dc).mul dp8)).add ((((c792.mul (dB.pow 2)).mul dE).mul (da.pow 2)).mul dj0)).add ((((c240.mul (dB.pow 2)).mul (dX.pow 2)).mul (da.pow 2)).mul dj0)).add ((((c72.mul (dB.pow 2)).mul dX).mul (da.pow 2)).mul dj1)).sub (((c264.mul (dB.pow 2)).mul (da.pow 2)).mul dj2)).sub (((((c60.mul dB).mul dC).mul dD).mul dE).mul (da.pow 2))).sub (((((c168.mul dB).mul dC).mul dD).mul (dX.pow 2)).mul (da.pow 2))).sub (((((c480.mul dB).mul dE).mul dX).mul (da.pow 2)).mul dj0)).add ((((c96.mul dB).mul dE).mul (da.pow 2)).mul dj1)).sub ((((c216.mul dB).mul dF).mul (da.pow 2)).mul dj0)).sub ((((c144.mul dB).mul (dX.pow 2)).mul (da.pow 2)).mul dj1)).add ((((c312.mul dB).mul dX).mul (da.pow 2)).mul dj2)).add (((c48.mul dB).mul (da.pow 2)).mul dj3)).add (((((c72.mul dC).mul dD).mul dE).mul dX).mul (da.pow 2))).sub ((((c12.mul dC).mul dD).mul dF).mul (da.pow 2))).add ((((c96.mul dC).mul dD).mul (dX.pow 3)).mul (da.pow 2))).add (((c96.mul (dE.pow 2)).mul (da.pow 2)).mul dj0)).sub ((((c96.mul dE).mul dX).mul (da.pow 2)).mul dj1)).sub (((c48.mul dE).mul (da.pow 2)).mul dj2)).add ((((c96.mul dF).mul dX).mul (da.pow 2)).mul dj0)).add (((c48.mul dF).mul (da.pow 2)).mul dj1)).add (((c48.mul dG).mul (da.pow 2)).mul dj0)).sub (((c96.mul (dX.pow 2)).mul (da.pow 2)).mul dj2)).sub (((c48.mul dX).mul (da.pow 2)).mul dj3))
  have val := (((((face.add err1).add err2).add err3).add err4).add err5)
  rw [←van] at val
  linear_combination val.unique (Reduces.zero O)

end QSR.Integration.Ord.AxisField.Lower
