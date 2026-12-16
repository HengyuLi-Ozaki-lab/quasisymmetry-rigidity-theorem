import ExpandP2k
import StepP2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem moveP2k {O : ValuationSubring K} {a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy : K}
    {a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ s₀ z₀ r₀ X₀ Y₀ B₀ E₀ dx₀ dy₀ ddy₀ : ResidueField O}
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
    (hr : Reduces O r r₀)
    (hX : Reduces O X X₀)
    (hY : Reduces O Y Y₀)
    (hB : Reduces O B B₀)
    (hE : Reduces O E E₀)
    (hdx : Reduces O dx dx₀)
    (hdy : Reduces O dy dy₀)
    (hddy : Reduces O ddy ddy₀)
    : Reduces O (stepP2k a b lam w t r5 r6 r7 r8 p s z r X Y B E dx dy ddy) (stepP2k a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ s₀ z₀ r₀ X₀ Y₀ B₀ E₀ dx₀ dy₀ ddy₀) := by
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
  obtain ⟨E₁,vE,wE⟩ := hE
  change O.subtype E₁ = _ at vE
  obtain ⟨dx₁,vdx,wdx⟩ := hdx
  change O.subtype dx₁ = _ at vdx
  obtain ⟨dy₁,vdy,wdy⟩ := hdy
  change O.subtype dy₁ = _ at vdy
  obtain ⟨ddy₁,vddy,wddy⟩ := hddy
  change O.subtype ddy₁ = _ at vddy
  refine ⟨stepP2k a₁ b₁ lam₁ w₁ t₁ r5₁ r6₁ r7₁ r8₁ p₁ s₁ z₁ r₁ X₁ Y₁ B₁ E₁ dx₁ dy₁ ddy₁,?_,?_⟩
  · change O.subtype (stepP2k a₁ b₁ lam₁ w₁ t₁ r5₁ r6₁ r7₁ r8₁ p₁ s₁ z₁ r₁ X₁ Y₁ B₁ E₁ dx₁ dy₁ ddy₁) = _
    simp only [stepP2k,coefficientP2k,leadingP2k,f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one,va,vb,vlam,vw,vt,vr5,vr6,vr7,vr8,vp,vs,vz,vr,vX,vY,vB,vE,vdx,vdy,vddy]
  · simp only [stepP2k,coefficientP2k,leadingP2k,f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one,wa,wb,wlam,ww,wt,wr5,wr6,wr7,wr8,wp,ws,wz,wr,wX,wY,wB,wE,wdx,wdy,wddy]

end QSR.Integration.Ord.AxisField.Lower
