import AdjustH2l
import EvalH2l
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem moveH2l {O : ValuationSubring K} {a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy w1 w2 w3 : K} {a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ s₀ z₀ r₀ X₀ Y₀ B₀ dx₀ dy₀ ddy₀ w1₀ w2₀ w3₀ : ResidueField O}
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
    (hdx : Reduces O dx dx₀)
    (hdy : Reduces O dy dy₀)
    (hddy : Reduces O ddy ddy₀)
    (hw1 : Reduces O w1 w1₀)
    (hw2 : Reduces O w2 w2₀)
    (hw3 : Reduces O w3 w3₀)
    : Reduces O (adjustH2l a b lam w t r5 r6 r7 r8 p s z r X Y B dx dy ddy w1 w2 w3) (adjustH2l a₀ b₀ lam₀ w₀ t₀ r5₀ r6₀ r7₀ r8₀ p₀ s₀ z₀ r₀ X₀ Y₀ B₀ dx₀ dy₀ ddy₀ w1₀ w2₀ w3₀) := by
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
  obtain ⟨w1₁,vw1,ww1⟩ := hw1
  change O.subtype w1₁ = _ at vw1
  obtain ⟨w2₁,vw2,ww2⟩ := hw2
  change O.subtype w2₁ = _ at vw2
  obtain ⟨w3₁,vw3,ww3⟩ := hw3
  change O.subtype w3₁ = _ at vw3
  refine ⟨adjustH2l a₁ b₁ lam₁ w₁ t₁ r5₁ r6₁ r7₁ r8₁ p₁ s₁ z₁ r₁ X₁ Y₁ B₁ dx₁ dy₁ ddy₁ w1₁ w2₁ w3₁,?_,?_⟩
  · change O.subtype (adjustH2l a₁ b₁ lam₁ w₁ t₁ r5₁ r6₁ r7₁ r8₁ p₁ s₁ z₁ r₁ X₁ Y₁ B₁ dx₁ dy₁ ddy₁ w1₁ w2₁ w3₁) = _
    simp only [adjustH2l,quadH2k,deltaH2l,thirdH2l,f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one,va,vb,vlam,vw,vt,vr5,vr6,vr7,vr8,vp,vs,vz,vr,vX,vY,vB,vdx,vdy,vddy,vw1,vw2,vw3]
  · simp only [adjustH2l,quadH2k,deltaH2l,thirdH2l,f2k,j2k,d2k,g2k,i2k,dq2k,n2k,q2k,v2k,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,map_one,wa,wb,wlam,ww,wt,wr5,wr6,wr7,wr8,wp,ws,wz,wr,wX,wY,wB,wdx,wdy,wddy,ww1,ww2,ww3]

end QSR.Integration.Ord.AxisField.Lower
