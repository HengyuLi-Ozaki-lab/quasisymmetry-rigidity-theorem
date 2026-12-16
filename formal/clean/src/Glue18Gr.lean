import Step18Gr
import Glue14Gr
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.UpperGr
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 1100000000
set_option maxRecDepth 240000
set_option synthInstance.maxHeartbeats 260000
variable {h : Job} (y : Initial h)
include y
theorem oknum440 : h.Has znum440 :=
  h.add_node (v:=pnum440) (q:=znum440)
    (h.cons y.hflux10 (h.cons y.hflux11 (h.cons (okvel330 y) (h.cons (okvel320 y) (h.cons (okvel310 y) (h.cons (okvel300 y) (h.cons y.hflux20 (h.cons y.hflux21 (h.cons y.hflux22 (h.cons (okvel220 y) (h.cons (okvel210 y) (h.cons (okvel200 y) (h.cons y.hflux30 (h.cons y.hflux31 (h.cons y.hflux32 (h.cons y.hflux33 (h.cons (okvel110 y) (h.cons (okvel100 y) (h.cons y.hflux44 (h.cons (okvel440 y) (h.cons y.hb (h.cons y.ha (h.cons (okpos430 y) h.empty)))))))))))))))))))))))
    (emit znum440.slot) dnum440
    (emit_val h.input znum440.slot (by change 1≤4 ∧ 4≤5 ∧ 4≤4 ∧ 0≤2; decide))
    anum440

theorem okpos540 : h.Has zpos540 :=
  h.add_node (v:=ppos540) (q:=zpos540)
    (h.cons y.hradial54 (h.cons (oknum100 y) (h.cons (okpos440 y) (h.cons (oknum101 y) (h.cons (okpos441 y) (h.cons (oknum102 y) (h.cons (okpos442 y) (h.cons (oknum110 y) (h.cons (okpos430 y) (h.cons (oknum111 y) (h.cons (okpos431 y) (h.cons (oknum112 y) (h.cons (okpos432 y) (h.cons (okpos420 y) (h.cons (okpos421 y) (h.cons (okpos422 y) (h.cons (okpos410 y) (h.cons (okpos411 y) (h.cons (okpos412 y) (h.cons (okpos400 y) (h.cons (okpos401 y) (h.cons (okpos402 y) (h.cons (oknum200 y) (h.cons (oknum201 y) (h.cons (oknum202 y) (h.cons (oknum210 y) (h.cons (okpos330 y) (h.cons (oknum211 y) (h.cons (okpos331 y) (h.cons (oknum212 y) (h.cons (okpos332 y) (h.cons (oknum220 y) (h.cons (okpos320 y) (h.cons (oknum221 y) (h.cons (okpos321 y) (h.cons (oknum222 y) (h.cons (okpos322 y) (h.cons (okpos310 y) (h.cons (okpos311 y) (h.cons (okpos312 y) (h.cons (okpos300 y) (h.cons (okpos301 y) (h.cons (okpos302 y) (h.cons (oknum300 y) (h.cons (oknum301 y) (h.cons (oknum302 y) (h.cons (oknum310 y) (h.cons (oknum311 y) (h.cons (oknum312 y) (h.cons (oknum320 y) (h.cons (okpos220 y) (h.cons (oknum321 y) (h.cons (okpos221 y) (h.cons (oknum322 y) (h.cons (okpos222 y) (h.cons (oknum330 y) (h.cons (okpos210 y) (h.cons (oknum331 y) (h.cons (okpos211 y) (h.cons (oknum332 y) (h.cons (okpos212 y) (h.cons (okpos200 y) (h.cons (okpos201 y) (h.cons (okpos202 y) (h.cons (oknum400 y) (h.cons (oknum401 y) (h.cons (oknum402 y) (h.cons (oknum410 y) (h.cons (oknum411 y) (h.cons (oknum412 y) (h.cons (oknum420 y) (h.cons (oknum421 y) (h.cons (oknum422 y) (h.cons (oknum430 y) (h.cons y.hpos110 (h.cons (oknum431 y) (h.cons y.hpos111 (h.cons (oknum432 y) (h.cons y.hpos112 (h.cons (oknum440 y) (h.cons y.hpos100 (h.cons (oknum441 y) (h.cons y.hpos101 (h.cons (oknum442 y) (h.cons y.hpos102 h.empty)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (emit zpos540.slot) dpos540
    (emit_val h.input zpos540.slot (by change 2≤5 ∧ 5≤5 ∧ 4≤5 ∧ 0≤2; decide))
    apos540

theorem okpos531 : h.Has zpos531 :=
  h.add_node (v:=ppos531) (q:=zpos531)
    (h.cons y.hik (h.cons y.hflux10 (h.cons (okvel430 y) (h.cons y.hflux11 (h.cons (okvel420 y) (h.cons (okvel410 y) (h.cons (okvel400 y) (h.cons y.hflux20 (h.cons (okvel330 y) (h.cons y.hflux21 (h.cons (okvel320 y) (h.cons y.hflux22 (h.cons (okvel310 y) (h.cons (okvel300 y) (h.cons y.hflux30 (h.cons y.hflux31 (h.cons (okvel220 y) (h.cons y.hflux32 (h.cons (okvel210 y) (h.cons y.hflux33 (h.cons (okvel200 y) (h.cons y.hflux40 (h.cons y.hflux41 (h.cons y.hflux42 (h.cons (okvel110 y) (h.cons y.hflux43 (h.cons (okvel100 y) (h.cons y.hflux53 (h.cons (okpos530 y) (h.cons y.hb (h.cons (okpos540 y) (h.cons y.ha (h.cons (okpos520 y) (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (okvel431 y) (h.cons (oknum102 y) (h.cons (okvel432 y) (h.cons (oknum110 y) (h.cons (oknum111 y) (h.cons (okvel421 y) (h.cons (oknum112 y) (h.cons (okvel422 y) (h.cons (okvel411 y) (h.cons (okvel412 y) (h.cons (okvel401 y) (h.cons (okvel402 y) (h.cons (oknum200 y) (h.cons (oknum201 y) (h.cons (okvel331 y) (h.cons (oknum202 y) (h.cons (okvel332 y) (h.cons (oknum210 y) (h.cons (oknum211 y) (h.cons (okvel321 y) (h.cons (oknum212 y) (h.cons (okvel322 y) (h.cons (oknum220 y) (h.cons (oknum221 y) (h.cons (okvel311 y) (h.cons (oknum222 y) (h.cons (okvel312 y) (h.cons (okvel301 y) (h.cons (okvel302 y) (h.cons (oknum300 y) (h.cons (oknum301 y) (h.cons (oknum302 y) (h.cons (oknum310 y) (h.cons (oknum311 y) (h.cons (okvel221 y) (h.cons (oknum312 y) (h.cons (okvel222 y) (h.cons (oknum320 y) (h.cons (oknum321 y) (h.cons (okvel211 y) (h.cons (oknum322 y) (h.cons (okvel212 y) (h.cons (oknum330 y) (h.cons (oknum331 y) (h.cons (okvel201 y) (h.cons (oknum332 y) (h.cons (okvel202 y) (h.cons (oknum400 y) (h.cons (oknum401 y) (h.cons (oknum402 y) (h.cons (oknum410 y) (h.cons (oknum411 y) (h.cons (oknum412 y) (h.cons (oknum420 y) (h.cons (oknum421 y) (h.cons (okvel111 y) (h.cons (oknum422 y) (h.cons (okvel112 y) (h.cons (oknum430 y) (h.cons (oknum431 y) (h.cons (okvel101 y) (h.cons (oknum432 y) (h.cons (okvel102 y) (h.cons y.hlongitudinal53 h.empty)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (emit zpos531.slot) dpos531
    (emit_val h.input zpos531.slot (by change 2≤5 ∧ 5≤5 ∧ 3≤5 ∧ 1≤2; decide))
    apos531

theorem okarea320 : h.Has zarea320 :=
  h.add_node (v:=parea320) (q:=zarea320)
    (h.cons y.hpos101 (h.cons (okpos432 y) (h.cons y.hpos102 (h.cons (okpos431 y) (h.cons (okpos422 y) (h.cons (okpos421 y) (h.cons (okpos412 y) (h.cons (okpos411 y) (h.cons (okpos201 y) (h.cons (okpos332 y) (h.cons (okpos202 y) (h.cons (okpos331 y) (h.cons (okpos211 y) (h.cons (okpos322 y) (h.cons (okpos212 y) (h.cons (okpos321 y) (h.cons (okpos312 y) (h.cons (okpos311 y) (h.cons (okpos301 y) (h.cons (okpos302 y) (h.cons (okpos222 y) (h.cons (okpos221 y) (h.cons (okpos401 y) (h.cons (okpos402 y) (h.cons y.hpos112 (h.cons y.hpos111 h.empty))))))))))))))))))))))))))
    (emit zarea320.slot) darea320
    (emit_val h.input zarea320.slot (by change 1≤3 ∧ 3≤3 ∧ 2≤3 ∧ 0≤2; decide))
    aarea320

theorem okarea321 : h.Has zarea321 :=
  h.add_node (v:=parea321) (q:=zarea321)
    (h.cons y.hpos102 (h.cons (okpos430 y) (h.cons y.hpos100 (h.cons (okpos432 y) (h.cons (okpos420 y) (h.cons (okpos422 y) (h.cons (okpos410 y) (h.cons (okpos412 y) (h.cons (okpos202 y) (h.cons (okpos330 y) (h.cons (okpos200 y) (h.cons (okpos332 y) (h.cons (okpos212 y) (h.cons (okpos320 y) (h.cons (okpos210 y) (h.cons (okpos322 y) (h.cons (okpos310 y) (h.cons (okpos312 y) (h.cons (okpos302 y) (h.cons (okpos300 y) (h.cons (okpos220 y) (h.cons (okpos222 y) (h.cons (okpos402 y) (h.cons (okpos400 y) (h.cons y.hpos110 (h.cons y.hpos112 h.empty))))))))))))))))))))))))))
    (emit zarea321.slot) darea321
    (emit_val h.input zarea321.slot (by change 1≤3 ∧ 3≤3 ∧ 2≤3 ∧ 1≤2; decide))
    aarea321

theorem okarea322 : h.Has zarea322 :=
  h.add_node (v:=parea322) (q:=zarea322)
    (h.cons y.hpos100 (h.cons (okpos431 y) (h.cons y.hpos101 (h.cons (okpos430 y) (h.cons (okpos421 y) (h.cons (okpos420 y) (h.cons (okpos411 y) (h.cons (okpos410 y) (h.cons (okpos200 y) (h.cons (okpos331 y) (h.cons (okpos201 y) (h.cons (okpos330 y) (h.cons (okpos210 y) (h.cons (okpos321 y) (h.cons (okpos211 y) (h.cons (okpos320 y) (h.cons (okpos311 y) (h.cons (okpos310 y) (h.cons (okpos300 y) (h.cons (okpos301 y) (h.cons (okpos221 y) (h.cons (okpos220 y) (h.cons (okpos400 y) (h.cons (okpos401 y) (h.cons y.hpos111 (h.cons y.hpos110 h.empty))))))))))))))))))))))))))
    (emit zarea322.slot) darea322
    (emit_val h.input zarea322.slot (by change 1≤3 ∧ 3≤3 ∧ 2≤3 ∧ 2≤2; decide))
    aarea322

theorem okpos532 : h.Has zpos532 :=
  h.add_node (v:=ppos532) (q:=zpos532)
    (h.cons y.hk (h.cons y.hmass42 (h.cons (okvel100 y) (h.cons (okarea320 y) (h.cons (okvel101 y) (h.cons (okarea321 y) (h.cons (okvel102 y) (h.cons (okarea322 y) (h.cons (okvel110 y) (h.cons (okarea310 y) (h.cons (okvel111 y) (h.cons (okarea311 y) (h.cons (okvel112 y) (h.cons (okarea312 y) (h.cons (okarea300 y) (h.cons (okarea301 y) (h.cons (okarea302 y) (h.cons (okvel200 y) (h.cons (okarea220 y) (h.cons (okvel201 y) (h.cons (okarea221 y) (h.cons (okvel202 y) (h.cons (okarea222 y) (h.cons (okvel210 y) (h.cons (okarea210 y) (h.cons (okvel211 y) (h.cons (okarea211 y) (h.cons (okvel212 y) (h.cons (okarea212 y) (h.cons (okvel220 y) (h.cons (okarea200 y) (h.cons (okvel221 y) (h.cons (okarea201 y) (h.cons (okvel222 y) (h.cons (okarea202 y) (h.cons (okvel300 y) (h.cons (okvel301 y) (h.cons (okvel302 y) (h.cons (okvel310 y) (h.cons (okarea110 y) (h.cons (okvel311 y) (h.cons (okarea111 y) (h.cons (okvel312 y) (h.cons (okarea112 y) (h.cons (okvel320 y) (h.cons (okarea100 y) (h.cons (okvel321 y) (h.cons (okarea101 y) (h.cons (okvel322 y) (h.cons (okarea102 y) (h.cons (okvel420 y) (h.cons (okpos201 y) (h.cons (okpos432 y) (h.cons (okpos202 y) (h.cons (okpos431 y) (h.cons (okpos211 y) (h.cons (okpos422 y) (h.cons (okpos212 y) (h.cons (okpos421 y) (h.cons (okpos412 y) (h.cons (okpos411 y) (h.cons (okpos301 y) (h.cons (okpos332 y) (h.cons (okpos302 y) (h.cons (okpos331 y) (h.cons (okpos311 y) (h.cons (okpos322 y) (h.cons (okpos312 y) (h.cons (okpos321 y) (h.cons (okpos401 y) (h.cons (okpos402 y) (h.cons (okpos222 y) (h.cons (okpos221 y) (h.cons (okpos521 y) (h.cons y.hkS (h.cons (okpos531 y) h.empty))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (emit zpos532.slot) dpos532
    (emit_val h.input zpos532.slot (by change 2≤5 ∧ 5≤5 ∧ 3≤5 ∧ 2≤2; decide))
    apos532

theorem okvel531 : h.Has zvel531 :=
  h.add_node (v:=pvel531) (q:=zvel531)
    (h.cons (okpos531 y) (h.cons y.hk (h.cons (okpos530 y) (h.cons y.htau (h.cons (okpos532 y) h.empty)))))
    (emit zvel531.slot) dvel531
    (emit_val h.input zvel531.slot (by change 1≤5 ∧ 5≤5 ∧ 3≤5 ∧ 1≤2; decide))
    avel531

theorem okpos550 : h.Has zpos550 :=
  h.add_node (v:=ppos550) (q:=zpos550)
    (h.cons y.hradial55 (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (oknum102 y) (h.cons (oknum110 y) (h.cons (okpos440 y) (h.cons (oknum111 y) (h.cons (okpos441 y) (h.cons (oknum112 y) (h.cons (okpos442 y) (h.cons (okpos430 y) (h.cons (okpos431 y) (h.cons (okpos432 y) (h.cons (okpos420 y) (h.cons (okpos421 y) (h.cons (okpos422 y) (h.cons (okpos410 y) (h.cons (okpos411 y) (h.cons (okpos412 y) (h.cons (okpos400 y) (h.cons (okpos401 y) (h.cons (okpos402 y) (h.cons (oknum200 y) (h.cons (oknum201 y) (h.cons (oknum202 y) (h.cons (oknum210 y) (h.cons (oknum211 y) (h.cons (oknum212 y) (h.cons (oknum220 y) (h.cons (okpos330 y) (h.cons (oknum221 y) (h.cons (okpos331 y) (h.cons (oknum222 y) (h.cons (okpos332 y) (h.cons (okpos320 y) (h.cons (okpos321 y) (h.cons (okpos322 y) (h.cons (okpos310 y) (h.cons (okpos311 y) (h.cons (okpos312 y) (h.cons (okpos300 y) (h.cons (okpos301 y) (h.cons (okpos302 y) (h.cons (oknum300 y) (h.cons (oknum301 y) (h.cons (oknum302 y) (h.cons (oknum310 y) (h.cons (oknum311 y) (h.cons (oknum312 y) (h.cons (oknum320 y) (h.cons (oknum321 y) (h.cons (oknum322 y) (h.cons (oknum330 y) (h.cons (okpos220 y) (h.cons (oknum331 y) (h.cons (okpos221 y) (h.cons (oknum332 y) (h.cons (okpos222 y) (h.cons (okpos210 y) (h.cons (okpos211 y) (h.cons (okpos212 y) (h.cons (okpos200 y) (h.cons (okpos201 y) (h.cons (okpos202 y) (h.cons (oknum400 y) (h.cons (oknum401 y) (h.cons (oknum402 y) (h.cons (oknum410 y) (h.cons (oknum411 y) (h.cons (oknum412 y) (h.cons (oknum420 y) (h.cons (oknum421 y) (h.cons (oknum422 y) (h.cons (oknum430 y) (h.cons (oknum431 y) (h.cons (oknum432 y) (h.cons (oknum440 y) (h.cons y.hpos110 (h.cons (oknum441 y) (h.cons y.hpos111 (h.cons (oknum442 y) (h.cons y.hpos112 (h.cons y.hpos100 (h.cons y.hpos101 (h.cons y.hpos102 h.empty)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (emit zpos550.slot) dpos550
    (emit_val h.input zpos550.slot (by change 2≤5 ∧ 5≤5 ∧ 5≤5 ∧ 0≤2; decide))
    apos550

theorem okpos541 : h.Has zpos541 :=
  h.add_node (v:=ppos541) (q:=zpos541)
    (h.cons y.hik (h.cons y.hflux10 (h.cons (okvel440 y) (h.cons y.hflux11 (h.cons (okvel430 y) (h.cons (okvel420 y) (h.cons (okvel410 y) (h.cons (okvel400 y) (h.cons y.hflux20 (h.cons y.hflux21 (h.cons (okvel330 y) (h.cons y.hflux22 (h.cons (okvel320 y) (h.cons (okvel310 y) (h.cons (okvel300 y) (h.cons y.hflux30 (h.cons y.hflux31 (h.cons y.hflux32 (h.cons (okvel220 y) (h.cons y.hflux33 (h.cons (okvel210 y) (h.cons (okvel200 y) (h.cons y.hflux40 (h.cons y.hflux41 (h.cons y.hflux42 (h.cons y.hflux43 (h.cons (okvel110 y) (h.cons y.hflux44 (h.cons (okvel100 y) (h.cons y.hflux54 (h.cons (okpos540 y) (h.cons y.hb (h.cons (okpos550 y) (h.cons y.ha (h.cons (okpos530 y) (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (okvel441 y) (h.cons (oknum102 y) (h.cons (okvel442 y) (h.cons (oknum110 y) (h.cons (oknum111 y) (h.cons (okvel431 y) (h.cons (oknum112 y) (h.cons (okvel432 y) (h.cons (okvel421 y) (h.cons (okvel422 y) (h.cons (okvel411 y) (h.cons (okvel412 y) (h.cons (okvel401 y) (h.cons (okvel402 y) (h.cons (oknum200 y) (h.cons (oknum201 y) (h.cons (oknum202 y) (h.cons (oknum210 y) (h.cons (oknum211 y) (h.cons (okvel331 y) (h.cons (oknum212 y) (h.cons (okvel332 y) (h.cons (oknum220 y) (h.cons (oknum221 y) (h.cons (okvel321 y) (h.cons (oknum222 y) (h.cons (okvel322 y) (h.cons (okvel311 y) (h.cons (okvel312 y) (h.cons (okvel301 y) (h.cons (okvel302 y) (h.cons (oknum300 y) (h.cons (oknum301 y) (h.cons (oknum302 y) (h.cons (oknum310 y) (h.cons (oknum311 y) (h.cons (oknum312 y) (h.cons (oknum320 y) (h.cons (oknum321 y) (h.cons (okvel221 y) (h.cons (oknum322 y) (h.cons (okvel222 y) (h.cons (oknum330 y) (h.cons (oknum331 y) (h.cons (okvel211 y) (h.cons (oknum332 y) (h.cons (okvel212 y) (h.cons (okvel201 y) (h.cons (okvel202 y) (h.cons (oknum400 y) (h.cons (oknum401 y) (h.cons (oknum402 y) (h.cons (oknum410 y) (h.cons (oknum411 y) (h.cons (oknum412 y) (h.cons (oknum420 y) (h.cons (oknum421 y) (h.cons (oknum422 y) (h.cons (oknum430 y) (h.cons (oknum431 y) (h.cons (okvel111 y) (h.cons (oknum432 y) (h.cons (okvel112 y) (h.cons (oknum440 y) (h.cons (oknum441 y) (h.cons (okvel101 y) (h.cons (oknum442 y) (h.cons (okvel102 y) (h.cons y.hlongitudinal54 h.empty))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (emit zpos541.slot) dpos541
    (emit_val h.input zpos541.slot (by change 2≤5 ∧ 5≤5 ∧ 4≤5 ∧ 1≤2; decide))
    apos541

theorem oknum531 : h.Has znum531 :=
  h.add_node (v:=pnum531) (q:=znum531)
    (h.cons y.hflux10 (h.cons (okvel431 y) (h.cons y.hflux11 (h.cons (okvel421 y) (h.cons (okvel411 y) (h.cons (okvel401 y) (h.cons y.hflux20 (h.cons (okvel331 y) (h.cons y.hflux21 (h.cons (okvel321 y) (h.cons y.hflux22 (h.cons (okvel311 y) (h.cons (okvel301 y) (h.cons y.hflux30 (h.cons y.hflux31 (h.cons (okvel221 y) (h.cons y.hflux32 (h.cons (okvel211 y) (h.cons y.hflux33 (h.cons (okvel201 y) (h.cons y.hflux40 (h.cons y.hflux41 (h.cons y.hflux42 (h.cons (okvel111 y) (h.cons y.hflux43 (h.cons (okvel101 y) (h.cons y.hflux53 (h.cons (okvel531 y) (h.cons y.hb (h.cons (okpos541 y) (h.cons y.ha (h.cons (okpos521 y) h.empty))))))))))))))))))))))))))))))))
    (emit znum531.slot) dnum531
    (emit_val h.input znum531.slot (by change 1≤5 ∧ 5≤5 ∧ 3≤5 ∧ 1≤2; decide))
    anum531

theorem okmag531 : h.Has zmag531 :=
  h.add_node (v:=pmag531) (q:=zmag531)
    (h.cons (oknum531 y) (h.cons y.hmass10 (h.cons (okmag431 y) (h.cons y.hmass11 (h.cons (okmag421 y) (h.cons (okmag411 y) (h.cons (okmag401 y) (h.cons y.hmass20 (h.cons (okmag331 y) (h.cons y.hmass21 (h.cons (okmag321 y) (h.cons y.hmass22 (h.cons (okmag311 y) (h.cons (okmag301 y) (h.cons y.hmass30 (h.cons y.hmass31 (h.cons (okmag221 y) (h.cons y.hmass32 (h.cons (okmag211 y) (h.cons y.hmass33 (h.cons (okmag201 y) (h.cons y.hmass40 (h.cons y.hmass41 (h.cons y.hmass42 (h.cons (okmag111 y) (h.cons y.hmass43 (h.cons (okmag101 y) (h.cons y.hmass53 h.empty))))))))))))))))))))))))))))
    (emit zmag531.slot) dmag531
    (emit_val h.input zmag531.slot (by change 1≤5 ∧ 5≤5 ∧ 3≤5 ∧ 1≤2; decide))
    amag531

theorem okvel532 : h.Has zvel532 :=
  h.add_node (v:=pvel532) (q:=zvel532)
    (h.cons (okpos532 y) (h.cons y.htau (h.cons (okpos531 y) h.empty)))
    (emit zvel532.slot) dvel532
    (emit_val h.input zvel532.slot (by change 1≤5 ∧ 5≤5 ∧ 3≤5 ∧ 2≤2; decide))
    avel532

theorem okarea330 : h.Has zarea330 :=
  h.add_node (v:=parea330) (q:=zarea330)
    (h.cons y.hpos101 (h.cons (okpos442 y) (h.cons y.hpos102 (h.cons (okpos441 y) (h.cons (okpos432 y) (h.cons (okpos431 y) (h.cons (okpos422 y) (h.cons (okpos421 y) (h.cons (okpos412 y) (h.cons (okpos411 y) (h.cons (okpos201 y) (h.cons (okpos202 y) (h.cons (okpos211 y) (h.cons (okpos332 y) (h.cons (okpos212 y) (h.cons (okpos331 y) (h.cons (okpos322 y) (h.cons (okpos321 y) (h.cons (okpos312 y) (h.cons (okpos311 y) (h.cons (okpos301 y) (h.cons (okpos302 y) (h.cons (okpos222 y) (h.cons (okpos221 y) (h.cons (okpos401 y) (h.cons (okpos402 y) (h.cons y.hpos112 (h.cons y.hpos111 h.empty))))))))))))))))))))))))))))
    (emit zarea330.slot) darea330
    (emit_val h.input zarea330.slot (by change 1≤3 ∧ 3≤3 ∧ 3≤3 ∧ 0≤2; decide))
    aarea330

theorem okarea331 : h.Has zarea331 :=
  h.add_node (v:=parea331) (q:=zarea331)
    (h.cons y.hpos102 (h.cons (okpos440 y) (h.cons y.hpos100 (h.cons (okpos442 y) (h.cons (okpos430 y) (h.cons (okpos432 y) (h.cons (okpos420 y) (h.cons (okpos422 y) (h.cons (okpos410 y) (h.cons (okpos412 y) (h.cons (okpos202 y) (h.cons (okpos200 y) (h.cons (okpos212 y) (h.cons (okpos330 y) (h.cons (okpos210 y) (h.cons (okpos332 y) (h.cons (okpos320 y) (h.cons (okpos322 y) (h.cons (okpos310 y) (h.cons (okpos312 y) (h.cons (okpos302 y) (h.cons (okpos300 y) (h.cons (okpos220 y) (h.cons (okpos222 y) (h.cons (okpos402 y) (h.cons (okpos400 y) (h.cons y.hpos110 (h.cons y.hpos112 h.empty))))))))))))))))))))))))))))
    (emit zarea331.slot) darea331
    (emit_val h.input zarea331.slot (by change 1≤3 ∧ 3≤3 ∧ 3≤3 ∧ 1≤2; decide))
    aarea331

theorem okarea332 : h.Has zarea332 :=
  h.add_node (v:=parea332) (q:=zarea332)
    (h.cons y.hpos100 (h.cons (okpos441 y) (h.cons y.hpos101 (h.cons (okpos440 y) (h.cons (okpos431 y) (h.cons (okpos430 y) (h.cons (okpos421 y) (h.cons (okpos420 y) (h.cons (okpos411 y) (h.cons (okpos410 y) (h.cons (okpos200 y) (h.cons (okpos201 y) (h.cons (okpos210 y) (h.cons (okpos331 y) (h.cons (okpos211 y) (h.cons (okpos330 y) (h.cons (okpos321 y) (h.cons (okpos320 y) (h.cons (okpos311 y) (h.cons (okpos310 y) (h.cons (okpos300 y) (h.cons (okpos301 y) (h.cons (okpos221 y) (h.cons (okpos220 y) (h.cons (okpos400 y) (h.cons (okpos401 y) (h.cons y.hpos111 (h.cons y.hpos110 h.empty))))))))))))))))))))))))))))
    (emit zarea332.slot) darea332
    (emit_val h.input zarea332.slot (by change 1≤3 ∧ 3≤3 ∧ 3≤3 ∧ 2≤2; decide))
    aarea332

theorem okpos542 : h.Has zpos542 :=
  h.add_node (v:=ppos542) (q:=zpos542)
    (h.cons y.hk (h.cons y.hmass43 (h.cons (okvel100 y) (h.cons (okarea330 y) (h.cons (okvel101 y) (h.cons (okarea331 y) (h.cons (okvel102 y) (h.cons (okarea332 y) (h.cons (okvel110 y) (h.cons (okarea320 y) (h.cons (okvel111 y) (h.cons (okarea321 y) (h.cons (okvel112 y) (h.cons (okarea322 y) (h.cons (okarea310 y) (h.cons (okarea311 y) (h.cons (okarea312 y) (h.cons (okarea300 y) (h.cons (okarea301 y) (h.cons (okarea302 y) (h.cons (okvel200 y) (h.cons (okvel201 y) (h.cons (okvel202 y) (h.cons (okvel210 y) (h.cons (okarea220 y) (h.cons (okvel211 y) (h.cons (okarea221 y) (h.cons (okvel212 y) (h.cons (okarea222 y) (h.cons (okvel220 y) (h.cons (okarea210 y) (h.cons (okvel221 y) (h.cons (okarea211 y) (h.cons (okvel222 y) (h.cons (okarea212 y) (h.cons (okarea200 y) (h.cons (okarea201 y) (h.cons (okarea202 y) (h.cons (okvel300 y) (h.cons (okvel301 y) (h.cons (okvel302 y) (h.cons (okvel310 y) (h.cons (okvel311 y) (h.cons (okvel312 y) (h.cons (okvel320 y) (h.cons (okarea110 y) (h.cons (okvel321 y) (h.cons (okarea111 y) (h.cons (okvel322 y) (h.cons (okarea112 y) (h.cons (okvel330 y) (h.cons (okarea100 y) (h.cons (okvel331 y) (h.cons (okarea101 y) (h.cons (okvel332 y) (h.cons (okarea102 y) (h.cons (okvel430 y) (h.cons (okpos201 y) (h.cons (okpos442 y) (h.cons (okpos202 y) (h.cons (okpos441 y) (h.cons (okpos211 y) (h.cons (okpos432 y) (h.cons (okpos212 y) (h.cons (okpos431 y) (h.cons (okpos422 y) (h.cons (okpos421 y) (h.cons (okpos412 y) (h.cons (okpos411 y) (h.cons (okpos301 y) (h.cons (okpos302 y) (h.cons (okpos311 y) (h.cons (okpos332 y) (h.cons (okpos312 y) (h.cons (okpos331 y) (h.cons (okpos321 y) (h.cons (okpos322 y) (h.cons (okpos401 y) (h.cons (okpos402 y) (h.cons (okpos222 y) (h.cons (okpos221 y) (h.cons (okpos531 y) (h.cons y.hkS (h.cons (okpos541 y) h.empty))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (emit zpos542.slot) dpos542
    (emit_val h.input zpos542.slot (by change 2≤5 ∧ 5≤5 ∧ 4≤5 ∧ 2≤2; decide))
    apos542

theorem oknum532 : h.Has znum532 :=
  h.add_node (v:=pnum532) (q:=znum532)
    (h.cons y.hflux10 (h.cons (okvel432 y) (h.cons y.hflux11 (h.cons (okvel422 y) (h.cons (okvel412 y) (h.cons (okvel402 y) (h.cons y.hflux20 (h.cons (okvel332 y) (h.cons y.hflux21 (h.cons (okvel322 y) (h.cons y.hflux22 (h.cons (okvel312 y) (h.cons (okvel302 y) (h.cons y.hflux30 (h.cons y.hflux31 (h.cons (okvel222 y) (h.cons y.hflux32 (h.cons (okvel212 y) (h.cons y.hflux33 (h.cons (okvel202 y) (h.cons y.hflux40 (h.cons y.hflux41 (h.cons y.hflux42 (h.cons (okvel112 y) (h.cons y.hflux43 (h.cons (okvel102 y) (h.cons y.hflux53 (h.cons (okvel532 y) (h.cons y.hb (h.cons (okpos542 y) (h.cons y.ha (h.cons (okpos522 y) h.empty))))))))))))))))))))))))))))))))
    (emit znum532.slot) dnum532
    (emit_val h.input znum532.slot (by change 1≤5 ∧ 5≤5 ∧ 3≤5 ∧ 2≤2; decide))
    anum532

theorem okmag532 : h.Has zmag532 :=
  h.add_node (v:=pmag532) (q:=zmag532)
    (h.cons (oknum532 y) (h.cons y.hmass10 (h.cons (okmag432 y) (h.cons y.hmass11 (h.cons (okmag422 y) (h.cons (okmag412 y) (h.cons (okmag402 y) (h.cons y.hmass20 (h.cons (okmag332 y) (h.cons y.hmass21 (h.cons (okmag322 y) (h.cons y.hmass22 (h.cons (okmag312 y) (h.cons (okmag302 y) (h.cons y.hmass30 (h.cons y.hmass31 (h.cons (okmag222 y) (h.cons y.hmass32 (h.cons (okmag212 y) (h.cons y.hmass33 (h.cons (okmag202 y) (h.cons y.hmass40 (h.cons y.hmass41 (h.cons y.hmass42 (h.cons (okmag112 y) (h.cons y.hmass43 (h.cons (okmag102 y) (h.cons y.hmass53 h.empty))))))))))))))))))))))))))))
    (emit zmag532.slot) dmag532
    (emit_val h.input zmag532.slot (by change 1≤5 ∧ 5≤5 ∧ 3≤5 ∧ 2≤2; decide))
    amag532

theorem okvel522 : h.Has zvel522 :=
  h.add_node (v:=pvel522) (q:=zvel522)
    (h.cons (okpos522 y) (h.cons y.htau (h.cons (okpos521 y) h.empty)))
    (emit zvel522.slot) dvel522
    (emit_val h.input zvel522.slot (by change 1≤5 ∧ 5≤5 ∧ 2≤5 ∧ 2≤2; decide))
    avel522

end QSR.Integration.LiveSx.StepGp.UpperGr
