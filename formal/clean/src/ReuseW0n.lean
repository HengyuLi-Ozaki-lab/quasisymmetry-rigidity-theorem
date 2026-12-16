import CoreW0n
import NodesW0n
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FourN
open QSR.Target QSR.LocalJet Third IsLocalRing Fast QSR.Projection QSR.Projection.Gauged
attribute [local instance 5000] Left.aK Left.vK Left.rK Left.sK Left.tK Left.wK
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

theorem tors : Matches h r ((domainParams h r).τ ()) Left.L20 :=
  reuse h r (Left.tors h r) (by decide +kernel)

theorem flux1 : Matches h r (c₁ (domainParams h r)) Left.L23 :=
  reuse h r (Left.flux1 h r) (by decide +kernel)

theorem ms00 : Matches h r ((density (domainParams h r)) 0 0) Left.L1 :=
  reuse h r (Left.ms00 h r) (by decide +kernel)

theorem sigma00 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 0 0) Left.L24 :=
  reuse h r (Left.sigma00 h r) (by decide +kernel)

theorem sq00 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 0 0) Left.L26 :=
  reuse h r (Left.sq00 h r) (by decide +kernel)

theorem cube00 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 0 0) Left.L28 :=
  reuse h r (Left.cube00 h r) (by decide +kernel)

theorem cur00 : Matches h r ((current (domainParams h r)) 0 0) Left.L1 :=
  reuse h r (Left.cur00 h r) (by decide +kernel)

theorem ms10 : Matches h r ((density (domainParams h r)) 1 0) Left.L42 :=
  reuse h r (Left.ms10 h r) (by decide +kernel)

theorem cur10 : Matches h r ((current (domainParams h r)) 1 0) Left.L43 :=
  reuse h r (Left.cur10 h r) (by decide +kernel)

theorem sigma10 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 1 0) Left.L50 :=
  reuse h r (Left.sigma10 h r) (by decide +kernel)

theorem sq10 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 1 0) Left.L53 :=
  reuse h r (Left.sq10 h r) (by decide +kernel)

theorem cube10 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 1 0) Left.L57 :=
  reuse h r (Left.cube10 h r) (by decide +kernel)

theorem mag2_10_0 : Matches h r ((magnetic (domainParams h r) 2 (pos (domainParams h r) (emptyPos 2) (emptyPos 3)) () 1 0).1) Left.L59 :=
  reuse h r (Left.mag2_10_0 h r) (by decide +kernel)

theorem mag2_10_1 : Matches h r ((magnetic (domainParams h r) 2 (pos (domainParams h r) (emptyPos 2) (emptyPos 3)) () 1 0).2.1) Left.L48 :=
  reuse h r (Left.mag2_10_1 h r) (by decide +kernel)

theorem mag2_10_2 : Matches h r ((magnetic (domainParams h r) 2 (pos (domainParams h r) (emptyPos 2) (emptyPos 3)) () 1 0).2.2) Left.L49 :=
  reuse h r (Left.mag2_10_2 h r) (by decide +kernel)

theorem ms01 : Matches h r ((density (domainParams h r)) 0 1) Left.L0 :=
  reuse h r (Left.ms01 h r) (by decide +kernel)

theorem cur01 : Matches h r ((current (domainParams h r)) 0 1) Left.L0 :=
  reuse h r (Left.cur01 h r) (by decide +kernel)

theorem ms11 : Matches h r ((density (domainParams h r)) 1 1) Left.L0 :=
  reuse h r (Left.ms11 h r) (by decide +kernel)

theorem cur11 : Matches h r ((current (domainParams h r)) 1 1) Left.L0 :=
  reuse h r (Left.cur11 h r) (by decide +kernel)

theorem sigma01 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 0 1) Left.L0 :=
  reuse h r (Left.sigma01 h r) (by decide +kernel)

theorem sq01 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 0 1) Left.L0 :=
  reuse h r (Left.sq01 h r) (by decide +kernel)

theorem cube01 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 0 1) Left.L0 :=
  reuse h r (Left.cube01 h r) (by decide +kernel)

theorem sigma11 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 1 1) Left.L0 :=
  reuse h r (Left.sigma11 h r) (by decide +kernel)

theorem sq11 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 1 1) Left.L0 :=
  reuse h r (Left.sq11 h r) (by decide +kernel)

theorem cube11 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 1 1) Left.L0 :=
  reuse h r (Left.cube11 h r) (by decide +kernel)

theorem mag2_11_0 : Matches h r ((magnetic (domainParams h r) 2 (pos (domainParams h r) (emptyPos 2) (emptyPos 3)) () 1 1).1) Left.L0 :=
  reuse h r (Left.mag2_11_0 h r) (by decide +kernel)

theorem mag2_11_1 : Matches h r ((magnetic (domainParams h r) 2 (pos (domainParams h r) (emptyPos 2) (emptyPos 3)) () 1 1).2.1) Left.L73 :=
  reuse h r (Left.mag2_11_1 h r) (by decide +kernel)

theorem mag2_11_2 : Matches h r ((magnetic (domainParams h r) 2 (pos (domainParams h r) (emptyPos 2) (emptyPos 3)) () 1 1).2.2) Left.L74 :=
  reuse h r (Left.mag2_11_2 h r) (by decide +kernel)

theorem ms20 : Matches h r ((density (domainParams h r)) 2 0) Left.L82 :=
  reuse h r (Left.ms20 h r) (by decide +kernel)

theorem cur20 : Matches h r ((current (domainParams h r)) 2 0) Left.L86 :=
  reuse h r (Left.cur20 h r) (by decide +kernel)

theorem tan2_0 : Matches h r ((jet2 (frame (domainParams h r)) (completeLayers (domainParams h r))).t 0 ()) Left.L89 :=
  reuse h r (Left.tan2_0 h r) (by decide +kernel)

theorem ms21 : Matches h r ((density (domainParams h r)) 2 1) Left.L97 :=
  reuse h r (Left.ms21 h r) (by decide +kernel)

theorem cur21 : Matches h r ((current (domainParams h r)) 2 1) Left.L99 :=
  reuse h r (Left.cur21 h r) (by decide +kernel)

theorem tan2_1 : Matches h r ((jet2 (frame (domainParams h r)) (completeLayers (domainParams h r))).t 1 ()) Left.L104 :=
  reuse h r (Left.tan2_1 h r) (by decide +kernel)

theorem ms02 : Matches h r ((density (domainParams h r)) 0 2) Left.L0 :=
  reuse h r (Left.ms02 h r) (by decide +kernel)

theorem cur02 : Matches h r ((current (domainParams h r)) 0 2) Left.L0 :=
  reuse h r (Left.cur02 h r) (by decide +kernel)

theorem ms12 : Matches h r ((density (domainParams h r)) 1 2) Left.L0 :=
  reuse h r (Left.ms12 h r) (by decide +kernel)

theorem cur12 : Matches h r ((current (domainParams h r)) 1 2) Left.L0 :=
  reuse h r (Left.cur12 h r) (by decide +kernel)

theorem ms22 : Matches h r ((density (domainParams h r)) 2 2) Left.L115 :=
  reuse h r (Left.ms22 h r) (by decide +kernel)

theorem cur22 : Matches h r ((current (domainParams h r)) 2 2) Left.L119 :=
  reuse h r (Left.cur22 h r) (by decide +kernel)

theorem tan2_2 : Matches h r ((jet2 (frame (domainParams h r)) (completeLayers (domainParams h r))).t 2 ()) Left.L123 :=
  reuse h r (Left.tan2_2 h r) (by decide +kernel)

theorem strength20 : Matches h r (strengthPair (domainParams h r) 2 0) Left.L85 :=
  reuse h r (Left.strength20 h r) (by decide +kernel)

theorem strength10 : Matches h r (strengthPair (domainParams h r) 1 0) Left.L0 :=
  reuse h r (Left.strength10 h r) (by decide +kernel)

theorem strength00 : Matches h r (strengthPair (domainParams h r) 0 0) Left.L1 :=
  reuse h r (Left.strength00 h r) (by decide +kernel)

theorem nrm2_0 : Matches h r ((jet2 (frame (domainParams h r)) (completeLayers (domainParams h r))).u 0 ()) Left.L139 :=
  reuse h r (Left.nrm2_0 h r) (by decide +kernel)

theorem strength21 : Matches h r (strengthPair (domainParams h r) 2 1) Left.L0 :=
  reuse h r (Left.strength21 h r) (by decide +kernel)

theorem strength11 : Matches h r (strengthPair (domainParams h r) 1 1) Left.L0 :=
  reuse h r (Left.strength11 h r) (by decide +kernel)

theorem strength01 : Matches h r (strengthPair (domainParams h r) 0 1) Left.L0 :=
  reuse h r (Left.strength01 h r) (by decide +kernel)

theorem nrm2_1 : Matches h r ((jet2 (frame (domainParams h r)) (completeLayers (domainParams h r))).u 1 ()) Left.L156 :=
  reuse h r (Left.nrm2_1 h r) (by decide +kernel)

theorem strength22 : Matches h r (strengthPair (domainParams h r) 2 2) Left.L118 :=
  reuse h r (Left.strength22 h r) (by decide +kernel)

theorem strength12 : Matches h r (strengthPair (domainParams h r) 1 2) Left.L0 :=
  reuse h r (Left.strength12 h r) (by decide +kernel)

theorem strength02 : Matches h r (strengthPair (domainParams h r) 0 2) Left.L0 :=
  reuse h r (Left.strength02 h r) (by decide +kernel)

theorem nrm2_2 : Matches h r ((jet2 (frame (domainParams h r)) (completeLayers (domainParams h r))).u 2 ()) Left.L171 :=
  reuse h r (Left.nrm2_2 h r) (by decide +kernel)

theorem bnrm2_0 : Matches h r ((jet2 (frame (domainParams h r)) (completeLayers (domainParams h r))).v 0 ()) Left.L181 :=
  reuse h r (Left.bnrm2_0 h r) (by decide +kernel)

theorem bnrm2_1 : Matches h r ((jet2 (frame (domainParams h r)) (completeLayers (domainParams h r))).v 1 ()) Left.L191 :=
  reuse h r (Left.bnrm2_1 h r) (by decide +kernel)

theorem invm4_00 : Matches h r (invM4 (domainParams h r) 0 0) Left.L193 :=
  reuse h r (Left.invm4_00 h r) (by decide +kernel)

theorem invm4_10 : Matches h r (invM4 (domainParams h r) 1 0) Left.L200 :=
  reuse h r (Left.invm4_10 h r) (by decide +kernel)

theorem invm4_01 : Matches h r (invM4 (domainParams h r) 0 1) Left.L0 :=
  reuse h r (Left.invm4_01 h r) (by decide +kernel)

theorem invm4_11 : Matches h r (invM4 (domainParams h r) 1 1) Left.L0 :=
  reuse h r (Left.invm4_11 h r) (by decide +kernel)

theorem sigma20 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 2 0) Left.L215 :=
  reuse h r (Left.sigma20 h r) (by decide +kernel)

theorem sq20 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 2 0) Left.L220 :=
  reuse h r (Left.sq20 h r) (by decide +kernel)

theorem cube20 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 2 0) Left.L226 :=
  reuse h r (Left.cube20 h r) (by decide +kernel)

theorem invm4_20 : Matches h r (invM4 (domainParams h r) 2 0) Left.L233 :=
  reuse h r (Left.invm4_20 h r) (by decide +kernel)

theorem sigma21 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 2 1) Left.L245 :=
  reuse h r (Left.sigma21 h r) (by decide +kernel)

theorem sq21 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 2 1) Left.L248 :=
  reuse h r (Left.sq21 h r) (by decide +kernel)

theorem cube21 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 2 1) Left.L252 :=
  reuse h r (Left.cube21 h r) (by decide +kernel)

theorem invm4_21 : Matches h r (invM4 (domainParams h r) 2 1) Left.L257 :=
  reuse h r (Left.invm4_21 h r) (by decide +kernel)

theorem sigma02 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 0 2) Left.L0 :=
  reuse h r (Left.sigma02 h r) (by decide +kernel)

theorem sq02 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 0 2) Left.L0 :=
  reuse h r (Left.sq02 h r) (by decide +kernel)

theorem cube02 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 0 2) Left.L0 :=
  reuse h r (Left.cube02 h r) (by decide +kernel)

theorem invm4_02 : Matches h r (invM4 (domainParams h r) 0 2) Left.L0 :=
  reuse h r (Left.invm4_02 h r) (by decide +kernel)

theorem sigma12 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 1 2) Left.L0 :=
  reuse h r (Left.sigma12 h r) (by decide +kernel)

theorem sq12 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 1 2) Left.L0 :=
  reuse h r (Left.sq12 h r) (by decide +kernel)

theorem cube12 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 1 2) Left.L0 :=
  reuse h r (Left.cube12 h r) (by decide +kernel)

theorem invm4_12 : Matches h r (invM4 (domainParams h r) 1 2) Left.L0 :=
  reuse h r (Left.invm4_12 h r) (by decide +kernel)

theorem sigma22 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 2 2) Left.L266 :=
  reuse h r (Left.sigma22 h r) (by decide +kernel)

theorem sq22 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 2 2) Left.L269 :=
  reuse h r (Left.sq22 h r) (by decide +kernel)

theorem cube22 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 2 2) Left.L273 :=
  reuse h r (Left.cube22 h r) (by decide +kernel)

theorem invm4_22 : Matches h r (invM4 (domainParams h r) 2 2) Left.L278 :=
  reuse h r (Left.invm4_22 h r) (by decide +kernel)

theorem pure2 : Matches h r ((jet2 (frame (domainParams h r)) (completeLayers (domainParams h r))).h ()) Left.L332 :=
  reuse h r (Left.pure2 h r) (by decide +kernel)

theorem ms30 : Matches h r ((density (domainParams h r)) 3 0) Left.L413 :=
  reuse h r (Left.ms30 h r) (by decide +kernel)

theorem cur30 : Matches h r ((current (domainParams h r)) 3 0) Left.L415 :=
  reuse h r (Left.cur30 h r) (by decide +kernel)

theorem tan3_0 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).t 0 ()) Left.L418 :=
  reuse h r (Left.tan3_0 h r) (by decide +kernel)

theorem ms31 : Matches h r ((density (domainParams h r)) 3 1) Left.L458 :=
  reuse h r (Left.ms31 h r) (by decide +kernel)

theorem cur31 : Matches h r ((current (domainParams h r)) 3 1) Left.L460 :=
  reuse h r (Left.cur31 h r) (by decide +kernel)

theorem tan3_1 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).t 1 ()) Left.L468 :=
  reuse h r (Left.tan3_1 h r) (by decide +kernel)

theorem ms32 : Matches h r ((density (domainParams h r)) 3 2) Left.L506 :=
  reuse h r (Left.ms32 h r) (by decide +kernel)

theorem cur32 : Matches h r ((current (domainParams h r)) 3 2) Left.L508 :=
  reuse h r (Left.cur32 h r) (by decide +kernel)

theorem tan3_2 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).t 2 ()) Left.L513 :=
  reuse h r (Left.tan3_2 h r) (by decide +kernel)

theorem ms03 : Matches h r ((density (domainParams h r)) 0 3) Left.L0 :=
  reuse h r (Left.ms03 h r) (by decide +kernel)

theorem cur03 : Matches h r ((current (domainParams h r)) 0 3) Left.L0 :=
  reuse h r (Left.cur03 h r) (by decide +kernel)

theorem ms13 : Matches h r ((density (domainParams h r)) 1 3) Left.L0 :=
  reuse h r (Left.ms13 h r) (by decide +kernel)

theorem cur13 : Matches h r ((current (domainParams h r)) 1 3) Left.L0 :=
  reuse h r (Left.cur13 h r) (by decide +kernel)

theorem ms23 : Matches h r ((density (domainParams h r)) 2 3) Left.L0 :=
  reuse h r (Left.ms23 h r) (by decide +kernel)

theorem cur23 : Matches h r ((current (domainParams h r)) 2 3) Left.L0 :=
  reuse h r (Left.cur23 h r) (by decide +kernel)

theorem ms33 : Matches h r ((density (domainParams h r)) 3 3) Left.L540 :=
  reuse h r (Left.ms33 h r) (by decide +kernel)

theorem cur33 : Matches h r ((current (domainParams h r)) 3 3) Left.L542 :=
  reuse h r (Left.cur33 h r) (by decide +kernel)

theorem tan3_3 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).t 3 ()) Left.L546 :=
  reuse h r (Left.tan3_3 h r) (by decide +kernel)

theorem strength30 : Matches h r (strengthPair (domainParams h r) 3 0) Left.L0 :=
  reuse h r (Left.strength30 h r) (by decide +kernel)

theorem nrm3_0 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).u 0 ()) Left.L567 :=
  reuse h r (Left.nrm3_0 h r) (by decide +kernel)

theorem strength31 : Matches h r (strengthPair (domainParams h r) 3 1) Left.L0 :=
  reuse h r (Left.strength31 h r) (by decide +kernel)

theorem nrm3_1 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).u 1 ()) Left.L596 :=
  reuse h r (Left.nrm3_1 h r) (by decide +kernel)

theorem strength32 : Matches h r (strengthPair (domainParams h r) 3 2) Left.L0 :=
  reuse h r (Left.strength32 h r) (by decide +kernel)

theorem nrm3_2 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).u 2 ()) Left.L629 :=
  reuse h r (Left.nrm3_2 h r) (by decide +kernel)

theorem strength33 : Matches h r (strengthPair (domainParams h r) 3 3) Left.L0 :=
  reuse h r (Left.strength33 h r) (by decide +kernel)

theorem strength23 : Matches h r (strengthPair (domainParams h r) 2 3) Left.L0 :=
  reuse h r (Left.strength23 h r) (by decide +kernel)

theorem strength13 : Matches h r (strengthPair (domainParams h r) 1 3) Left.L0 :=
  reuse h r (Left.strength13 h r) (by decide +kernel)

theorem strength03 : Matches h r (strengthPair (domainParams h r) 0 3) Left.L0 :=
  reuse h r (Left.strength03 h r) (by decide +kernel)

theorem nrm3_3 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).u 3 ()) Left.L653 :=
  reuse h r (Left.nrm3_3 h r) (by decide +kernel)

theorem bnrm3_0 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).v 0 ()) Left.L692 :=
  reuse h r (Left.bnrm3_0 h r) (by decide +kernel)

theorem bnrm3_1 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).v 1 ()) Left.L757 :=
  reuse h r (Left.bnrm3_1 h r) (by decide +kernel)

theorem bnrm3_2 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).v 2 ()) Left.L810 :=
  reuse h r (Left.bnrm3_2 h r) (by decide +kernel)

theorem sigma30 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 3 0) Left.L856 :=
  reuse h r (Left.sigma30 h r) (by decide +kernel)

theorem sq30 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 3 0) Left.L863 :=
  reuse h r (Left.sq30 h r) (by decide +kernel)

theorem cube30 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 3 0) Left.L871 :=
  reuse h r (Left.cube30 h r) (by decide +kernel)

theorem invm4_30 : Matches h r (invM4 (domainParams h r) 3 0) Left.L880 :=
  reuse h r (Left.invm4_30 h r) (by decide +kernel)

theorem sigma31 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 3 1) Left.L904 :=
  reuse h r (Left.sigma31 h r) (by decide +kernel)

theorem sq31 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 3 1) Left.L911 :=
  reuse h r (Left.sq31 h r) (by decide +kernel)

theorem cube31 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 3 1) Left.L919 :=
  reuse h r (Left.cube31 h r) (by decide +kernel)

theorem invm4_31 : Matches h r (invM4 (domainParams h r) 3 1) Left.L928 :=
  reuse h r (Left.invm4_31 h r) (by decide +kernel)

theorem sigma32 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 3 2) Left.L976 :=
  reuse h r (Left.sigma32 h r) (by decide +kernel)

theorem sq32 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 3 2) Left.L983 :=
  reuse h r (Left.sq32 h r) (by decide +kernel)

theorem cube32 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 3 2) Left.L991 :=
  reuse h r (Left.cube32 h r) (by decide +kernel)

theorem invm4_32 : Matches h r (invM4 (domainParams h r) 3 2) Left.L1000 :=
  reuse h r (Left.invm4_32 h r) (by decide +kernel)

theorem curlGoal21 : Matches h r (curlTarget (domainParams h r) 2 1) Left.L1016 :=
  reuse h r (Left.curlGoal21 h r) (by decide +kernel)

theorem pure3 : Matches h r ((jet3 (frame (domainParams h r)) (completeLayers (domainParams h r))).h ()) Left.L1059 :=
  reuse h r (Left.pure3 h r) (by decide +kernel)

theorem curlGoal20 : Matches h r (curlTarget (domainParams h r) 2 0) Left.L1082 :=
  reuse h r (Left.curlGoal20 h r) (by decide +kernel)

theorem sigma03 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 0 3) Left.L0 :=
  reuse h r (Left.sigma03 h r) (by decide +kernel)

theorem sq03 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 0 3) Left.L0 :=
  reuse h r (Left.sq03 h r) (by decide +kernel)

theorem cube03 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 0 3) Left.L0 :=
  reuse h r (Left.cube03 h r) (by decide +kernel)

theorem invm4_03 : Matches h r (invM4 (domainParams h r) 0 3) Left.L0 :=
  reuse h r (Left.invm4_03 h r) (by decide +kernel)

theorem sigma13 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 1 3) Left.L0 :=
  reuse h r (Left.sigma13 h r) (by decide +kernel)

theorem sq13 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 1 3) Left.L0 :=
  reuse h r (Left.sq13 h r) (by decide +kernel)

theorem cube13 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 1 3) Left.L0 :=
  reuse h r (Left.cube13 h r) (by decide +kernel)

theorem invm4_13 : Matches h r (invM4 (domainParams h r) 1 3) Left.L0 :=
  reuse h r (Left.invm4_13 h r) (by decide +kernel)

theorem sigma23 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 2 3) Left.L0 :=
  reuse h r (Left.sigma23 h r) (by decide +kernel)

theorem sq23 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 2 3) Left.L0 :=
  reuse h r (Left.sq23 h r) (by decide +kernel)

theorem cube23 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 2 3) Left.L0 :=
  reuse h r (Left.cube23 h r) (by decide +kernel)

theorem invm4_23 : Matches h r (invM4 (domainParams h r) 2 3) Left.L0 :=
  reuse h r (Left.invm4_23 h r) (by decide +kernel)

theorem sigma33 : Matches h r ((term 0 0 (1:K) - (density (domainParams h r)) : Series K) 3 3) Left.L1164 :=
  reuse h r (Left.sigma33 h r) (by decide +kernel)

theorem sq33 : Matches h r ((conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 3 3) Left.L1167 :=
  reuse h r (Left.sq33 h r) (by decide +kernel)

theorem cube33 : Matches h r ((conv (fun x y : K => x*y) (conv (fun x y : K => x*y) (term 0 0 (1:K) - (density (domainParams h r)) : Series K) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) (term 0 0 (1:K) - (density (domainParams h r)) : Series K)) 3 3) Left.L1171 :=
  reuse h r (Left.cube33 h r) (by decide +kernel)

theorem invm4_33 : Matches h r (invM4 (domainParams h r) 3 3) Left.L1176 :=
  reuse h r (Left.invm4_33 h r) (by decide +kernel)

theorem curlGoal22 : Matches h r (curlTarget (domainParams h r) 2 2) Left.L1194 :=
  reuse h r (Left.curlGoal22 h r) (by decide +kernel)


end QSR.Integration.Ord.AxisField.Lower.FourN
