import LiftG2k
import Clear2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem glueG2k {O : ValuationSubring K} {η E a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J : K} {a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ s₀ z₀ X₀ Y₀ B₀ dx₀ dy₀ ddy₀ A₀ J₀ : ResidueField O}
    (co : ConstantsIn O) (ne : η≠0) (nr : r≠0) (he : η=r*E) (hE : Reduces O E 0)
    (sq : s^2+4*a^2=0) (eq : s*t-(4*(p+2)+r*B)*z=0)
    (eA : A*t^2-s=0) (eJ : J*s-a*(3*lam-r5)=0)
    (ha : Reduces O a a₀)
    (hb : Reduces O b b₀)
    (hlam : Reduces O lam lam₀)
    (hw : Reduces O w w₀)
    (ht : Reduces O t t₀)
    (hr5 : Reduces O r5 r5₀)
    (hr6 : Reduces O r6 r6₀)
    (hr7 : Reduces O r7 r7₀)
    (hr8 : Reduces O r8 r8₀)
    (hp : Reduces O p p₀)
    (hs : Reduces O s s₀)
    (hz : Reduces O z z₀)
    (hr : Reduces O r 0)
    (hX : Reduces O X X₀)
    (hY : Reduces O Y Y₀)
    (hB : Reduces O B B₀)
    (hdx : Reduces O dx dx₀)
    (hdy : Reduces O dy dy₀)
    (hddy : Reduces O ddy ddy₀)
    (hA : Reduces O A A₀)
    (hJ : Reduces O J J₀)
    (ns : s₀≠0) (nt : t₀≠0) (na : a₀≠0) (nz : z₀≠0)
    (sm : (firstG2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)) +
      r*E*forceG2j a b lam w t r5 r6 r7 r8 p (f2k p (r*X)) (j2k p (r*X) (r*dx)) s z (z*d2k p (r*Y)) (z*g2k p (r*X) (r*Y) (r*dy)) (z*i2k p (r*X) (r*Y) (r*dx) (r*dy) (r*ddy)))/η^2∈O) :
    Reduces O (r⁻¹*rowG2k p t w A J X Y B E dx dy ddy) (-quadG2k p₀ 0 X₀ Y₀ B₀ dx₀ dy₀) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have num (i : ℕ) : Reduces O (i:K) i := by simpa only [map_natCast] using co.specialize (i:ℂ)
  have ra := hs.mul (ht.pow 2)
  have rm := ra.mul ((((((num 16).neg.mul (ha.pow 2)).mul hs).mul ht)).mul hz)
  try simp only [Nat.cast_ofNat] at rm
  have exp := expandG2k a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy sq eq
  obtain ⟨u,iu,eu⟩ : ∃ u ∈ O, shiftG2k a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J=r*u := by
    obtain ⟨a₁,va,wa⟩ := ha
    change O.subtype a₁ = _ at va
    obtain ⟨b₁,vb,wb⟩ := hb
    change O.subtype b₁ = _ at vb
    obtain ⟨lam₁,vlam,wlam⟩ := hlam
    change O.subtype lam₁ = _ at vlam
    obtain ⟨w₁,vw,ww⟩ := hw
    change O.subtype w₁ = _ at vw
    obtain ⟨t₁,vt,wt⟩ := ht
    change O.subtype t₁ = _ at vt
    obtain ⟨r5₁,vr5,wr5⟩ := hr5
    change O.subtype r5₁ = _ at vr5
    obtain ⟨r6₁,vr6,wr6⟩ := hr6
    change O.subtype r6₁ = _ at vr6
    obtain ⟨r7₁,vr7,wr7⟩ := hr7
    change O.subtype r7₁ = _ at vr7
    obtain ⟨r8₁,vr8,wr8⟩ := hr8
    change O.subtype r8₁ = _ at vr8
    obtain ⟨p₁,vp,wp⟩ := hp
    change O.subtype p₁ = _ at vp
    obtain ⟨s₁,vs,ws⟩ := hs
    change O.subtype s₁ = _ at vs
    obtain ⟨z₁,vz,wz⟩ := hz
    change O.subtype z₁ = _ at vz
    obtain ⟨r₁,vr,wr⟩ := hr
    change O.subtype r₁ = _ at vr
    obtain ⟨X₁,vX,wX⟩ := hX
    change O.subtype X₁ = _ at vX
    obtain ⟨Y₁,vY,wY⟩ := hY
    change O.subtype Y₁ = _ at vY
    obtain ⟨B₁,vB,wB⟩ := hB
    change O.subtype B₁ = _ at vB
    obtain ⟨dx₁,vdx,wdx⟩ := hdx
    change O.subtype dx₁ = _ at vdx
    obtain ⟨dy₁,vdy,wdy⟩ := hdy
    change O.subtype dy₁ = _ at vdy
    obtain ⟨ddy₁,vddy,wddy⟩ := hddy
    change O.subtype ddy₁ = _ at vddy
    obtain ⟨A₁,vA,wA⟩ := hA
    change O.subtype A₁ = _ at vA
    obtain ⟨J₁,vJ,wJ⟩ := hJ
    change O.subtype J₁ = _ at vJ
    have b : r₁ ∣ shiftG2k a₁ b₁ lam₁ w₁ t₁ r5₁ r6₁ r7₁ r8₁ p₁ s₁ z₁ r₁ X₁ Y₁ B₁ dx₁ dy₁ ddy₁ A₁ J₁ := by
      apply divShiftG2k
      all_goals apply (show Function.Injective O.subtype from fun _ _ e => Subtype.ext e)
      all_goals simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one,va,vlam,vw,vt,vr5,vp,vs,vz,vr,vB,vA,vJ]
      all_goals assumption
    obtain ⟨u,hu⟩ := b
    refine ⟨u,u.property,?_⟩
    have d := congrArg O.subtype hu
    rw [mapShiftG2k,map_mul,va,vb,vlam,vw,vt,vr5,vr6,vr7,vr8,vp,vs,vz,vr,vX,vY,vB,vdx,vdy,vddy,vA,vJ] at d
    exact d
  have rq : Reduces O (quadG2k p r X Y B dx dy) (quadG2k p₀ 0 X₀ Y₀ B₀ dx₀ dy₀) := by
    obtain ⟨p₁,vp,wp⟩ := hp
    change O.subtype p₁ = _ at vp
    obtain ⟨r₁,vr,wr⟩ := hr
    change O.subtype r₁ = _ at vr
    obtain ⟨X₁,vX,wX⟩ := hX
    change O.subtype X₁ = _ at vX
    obtain ⟨Y₁,vY,wY⟩ := hY
    change O.subtype Y₁ = _ at vY
    obtain ⟨B₁,vB,wB⟩ := hB
    change O.subtype B₁ = _ at vB
    obtain ⟨dx₁,vdx,wdx⟩ := hdx
    change O.subtype dx₁ = _ at vdx
    obtain ⟨dy₁,vdy,wdy⟩ := hdy
    change O.subtype dy₁ = _ at vdy
    refine ⟨quadG2k p₁ r₁ X₁ Y₁ B₁ dx₁ dy₁,?_,?_⟩
    · change O.subtype (quadG2k p₁ r₁ X₁ Y₁ B₁ dx₁ dy₁)=_
      simp only [quadG2k,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one,vp,vr,vX,vY,vB,vdx,vdy]
    · simp only [quadG2k,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one,wp,wr,wX,wY,wB,wdx,wdy]
  refine clear2k ne nr he hE sm (as_member ra) iu rm ?_ rq exp ?_
  · repeat' apply mul_ne_zero
    all_goals first | assumption | exact pow_ne_zero _ nt | exact pow_ne_zero _ na | norm_num
  · rw [splitG2k E a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy A J,eu]

end QSR.Integration.Ord.AxisField.Lower
