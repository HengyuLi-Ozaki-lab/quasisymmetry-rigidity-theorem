import Step00Gr
import Final0al
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.UpperGr
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 1100000000
set_option maxRecDepth 240000
set_option synthInstance.maxHeartbeats 260000
variable {h : Job} (y : Initial h)
include y
theorem okvel100 : h.Has zvel100 :=
  h.add_node (v:=pvel100) (q:=zvel100)
    (h.cons y.hpos100 (h.cons y.hk (h.cons y.hpos101 h.empty)))
    (emit zvel100.slot) dvel100
    (emit_val h.input zvel100.slot (by change 1≤1 ∧ 1≤5 ∧ 0≤1 ∧ 0≤2; decide))
    avel100

theorem oknum100 : h.Has znum100 :=
  h.add_node (v:=pnum100) (q:=znum100)
    (h.cons y.hflux10 (h.cons (okvel100 y) (h.cons y.hb (h.cons y.hpos110 h.empty))))
    (emit znum100.slot) dnum100
    (emit_val h.input znum100.slot (by change 1≤1 ∧ 1≤5 ∧ 0≤1 ∧ 0≤2; decide))
    anum100

theorem okvel101 : h.Has zvel101 :=
  h.add_node (v:=pvel101) (q:=zvel101)
    (h.cons y.hpos101 (h.cons y.hk (h.cons y.hpos100 (h.cons y.htau (h.cons y.hpos102 h.empty)))))
    (emit zvel101.slot) dvel101
    (emit_val h.input zvel101.slot (by change 1≤1 ∧ 1≤5 ∧ 0≤1 ∧ 1≤2; decide))
    avel101

theorem oknum101 : h.Has znum101 :=
  h.add_node (v:=pnum101) (q:=znum101)
    (h.cons y.hflux10 (h.cons (okvel101 y) (h.cons y.hb (h.cons y.hpos111 h.empty))))
    (emit znum101.slot) dnum101
    (emit_val h.input znum101.slot (by change 1≤1 ∧ 1≤5 ∧ 0≤1 ∧ 1≤2; decide))
    anum101

theorem okvel102 : h.Has zvel102 :=
  h.add_node (v:=pvel102) (q:=zvel102)
    (h.cons y.hpos102 (h.cons y.htau (h.cons y.hpos101 h.empty)))
    (emit zvel102.slot) dvel102
    (emit_val h.input zvel102.slot (by change 1≤1 ∧ 1≤5 ∧ 0≤1 ∧ 2≤2; decide))
    avel102

theorem oknum102 : h.Has znum102 :=
  h.add_node (v:=pnum102) (q:=znum102)
    (h.cons y.hflux10 (h.cons (okvel102 y) (h.cons y.hb (h.cons y.hpos112 h.empty))))
    (emit znum102.slot) dnum102
    (emit_val h.input znum102.slot (by change 1≤1 ∧ 1≤5 ∧ 0≤1 ∧ 2≤2; decide))
    anum102

theorem okpos200 : h.Has zpos200 :=
  h.add_node (v:=ppos200) (q:=zpos200)
    (h.cons y.hradial20 (h.cons (oknum100 y) (h.cons y.hpos100 (h.cons (oknum101 y) (h.cons y.hpos101 (h.cons (oknum102 y) (h.cons y.hpos102 h.empty)))))))
    (emit zpos200.slot) dpos200
    (emit_val h.input zpos200.slot (by change 2≤2 ∧ 2≤5 ∧ 0≤2 ∧ 0≤2; decide))
    apos200

theorem okvel110 : h.Has zvel110 :=
  h.add_node (v:=pvel110) (q:=zvel110)
    (h.cons y.hpos110 (h.cons y.hk (h.cons y.hpos111 h.empty)))
    (emit zvel110.slot) dvel110
    (emit_val h.input zvel110.slot (by change 1≤1 ∧ 1≤5 ∧ 1≤1 ∧ 0≤2; decide))
    avel110

theorem oknum110 : h.Has znum110 :=
  h.add_node (v:=pnum110) (q:=znum110)
    (h.cons y.hflux11 (h.cons (okvel110 y) (h.cons y.hb (h.cons y.ha (h.cons y.hpos100 h.empty)))))
    (emit znum110.slot) dnum110
    (emit_val h.input znum110.slot (by change 1≤1 ∧ 1≤5 ∧ 1≤1 ∧ 0≤2; decide))
    anum110

theorem okvel111 : h.Has zvel111 :=
  h.add_node (v:=pvel111) (q:=zvel111)
    (h.cons y.hpos111 (h.cons y.hk (h.cons y.hpos110 (h.cons y.htau (h.cons y.hpos112 h.empty)))))
    (emit zvel111.slot) dvel111
    (emit_val h.input zvel111.slot (by change 1≤1 ∧ 1≤5 ∧ 1≤1 ∧ 1≤2; decide))
    avel111

theorem oknum111 : h.Has znum111 :=
  h.add_node (v:=pnum111) (q:=znum111)
    (h.cons y.hflux11 (h.cons (okvel111 y) (h.cons y.hb (h.cons y.ha (h.cons y.hpos101 h.empty)))))
    (emit znum111.slot) dnum111
    (emit_val h.input znum111.slot (by change 1≤1 ∧ 1≤5 ∧ 1≤1 ∧ 1≤2; decide))
    anum111

theorem okvel112 : h.Has zvel112 :=
  h.add_node (v:=pvel112) (q:=zvel112)
    (h.cons y.hpos112 (h.cons y.htau (h.cons y.hpos111 h.empty)))
    (emit zvel112.slot) dvel112
    (emit_val h.input zvel112.slot (by change 1≤1 ∧ 1≤5 ∧ 1≤1 ∧ 2≤2; decide))
    avel112

theorem oknum112 : h.Has znum112 :=
  h.add_node (v:=pnum112) (q:=znum112)
    (h.cons y.hflux11 (h.cons (okvel112 y) (h.cons y.hb (h.cons y.ha (h.cons y.hpos102 h.empty)))))
    (emit znum112.slot) dnum112
    (emit_val h.input znum112.slot (by change 1≤1 ∧ 1≤5 ∧ 1≤1 ∧ 2≤2; decide))
    anum112

theorem okpos210 : h.Has zpos210 :=
  h.add_node (v:=ppos210) (q:=zpos210)
    (h.cons y.hradial21 (h.cons (oknum100 y) (h.cons y.hpos110 (h.cons (oknum101 y) (h.cons y.hpos111 (h.cons (oknum102 y) (h.cons y.hpos112 (h.cons (oknum110 y) (h.cons y.hpos100 (h.cons (oknum111 y) (h.cons y.hpos101 (h.cons (oknum112 y) (h.cons y.hpos102 h.empty)))))))))))))
    (emit zpos210.slot) dpos210
    (emit_val h.input zpos210.slot (by change 2≤2 ∧ 2≤5 ∧ 1≤2 ∧ 0≤2; decide))
    apos210

theorem okpos201 : h.Has zpos201 :=
  h.add_node (v:=ppos201) (q:=zpos201)
    (h.cons y.hik (h.cons y.hflux10 (h.cons (okvel100 y) (h.cons y.hflux20 (h.cons (okpos200 y) (h.cons y.hb (h.cons (okpos210 y) (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (okvel101 y) (h.cons (oknum102 y) (h.cons (okvel102 y) (h.cons y.hlongitudinal20 h.empty)))))))))))))
    (emit zpos201.slot) dpos201
    (emit_val h.input zpos201.slot (by change 2≤2 ∧ 2≤5 ∧ 0≤2 ∧ 1≤2; decide))
    apos201

theorem okvel200 : h.Has zvel200 :=
  h.add_node (v:=pvel200) (q:=zvel200)
    (h.cons (okpos200 y) (h.cons y.hk (h.cons (okpos201 y) h.empty)))
    (emit zvel200.slot) dvel200
    (emit_val h.input zvel200.slot (by change 1≤2 ∧ 2≤5 ∧ 0≤2 ∧ 0≤2; decide))
    avel200

theorem oknum200 : h.Has znum200 :=
  h.add_node (v:=pnum200) (q:=znum200)
    (h.cons y.hflux10 (h.cons (okvel100 y) (h.cons y.hflux20 (h.cons (okvel200 y) (h.cons y.hb (h.cons (okpos210 y) h.empty))))))
    (emit znum200.slot) dnum200
    (emit_val h.input znum200.slot (by change 1≤2 ∧ 2≤5 ∧ 0≤2 ∧ 0≤2; decide))
    anum200

theorem okmag100 : h.Has zmag100 :=
  h.add_node (v:=pmag100) (q:=zmag100)
    (h.cons (oknum100 y) (h.cons y.hmass10 h.empty))
    (emit zmag100.slot) dmag100
    (emit_val h.input zmag100.slot (by change 1≤1 ∧ 1≤5 ∧ 0≤1 ∧ 0≤2; decide))
    amag100

theorem okmag200 : h.Has zmag200 :=
  h.add_node (v:=pmag200) (q:=zmag200)
    (h.cons (oknum200 y) (h.cons y.hmass10 (h.cons (okmag100 y) (h.cons y.hmass20 h.empty))))
    (emit zmag200.slot) dmag200
    (emit_val h.input zmag200.slot (by change 1≤2 ∧ 2≤5 ∧ 0≤2 ∧ 0≤2; decide))
    amag200

theorem okpos220 : h.Has zpos220 :=
  h.add_node (v:=ppos220) (q:=zpos220)
    (h.cons y.hradial22 (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (oknum102 y) (h.cons (oknum110 y) (h.cons y.hpos110 (h.cons (oknum111 y) (h.cons y.hpos111 (h.cons (oknum112 y) (h.cons y.hpos112 (h.cons y.hpos100 (h.cons y.hpos101 (h.cons y.hpos102 h.empty)))))))))))))
    (emit zpos220.slot) dpos220
    (emit_val h.input zpos220.slot (by change 2≤2 ∧ 2≤5 ∧ 2≤2 ∧ 0≤2; decide))
    apos220

theorem okpos211 : h.Has zpos211 :=
  h.add_node (v:=ppos211) (q:=zpos211)
    (h.cons y.hik (h.cons y.hflux10 (h.cons (okvel110 y) (h.cons y.hflux11 (h.cons (okvel100 y) (h.cons y.hflux21 (h.cons (okpos210 y) (h.cons y.hb (h.cons (okpos220 y) (h.cons y.ha (h.cons (okpos200 y) (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (okvel111 y) (h.cons (oknum102 y) (h.cons (okvel112 y) (h.cons (oknum110 y) (h.cons (oknum111 y) (h.cons (okvel101 y) (h.cons (oknum112 y) (h.cons (okvel102 y) (h.cons y.hlongitudinal21 h.empty))))))))))))))))))))))
    (emit zpos211.slot) dpos211
    (emit_val h.input zpos211.slot (by change 2≤2 ∧ 2≤5 ∧ 1≤2 ∧ 1≤2; decide))
    apos211

theorem okvel210 : h.Has zvel210 :=
  h.add_node (v:=pvel210) (q:=zvel210)
    (h.cons (okpos210 y) (h.cons y.hk (h.cons (okpos211 y) h.empty)))
    (emit zvel210.slot) dvel210
    (emit_val h.input zvel210.slot (by change 1≤2 ∧ 2≤5 ∧ 1≤2 ∧ 0≤2; decide))
    avel210

theorem oknum210 : h.Has znum210 :=
  h.add_node (v:=pnum210) (q:=znum210)
    (h.cons y.hflux10 (h.cons (okvel110 y) (h.cons y.hflux11 (h.cons (okvel100 y) (h.cons y.hflux21 (h.cons (okvel210 y) (h.cons y.hb (h.cons (okpos220 y) (h.cons y.ha (h.cons (okpos200 y) h.empty))))))))))
    (emit znum210.slot) dnum210
    (emit_val h.input znum210.slot (by change 1≤2 ∧ 2≤5 ∧ 1≤2 ∧ 0≤2; decide))
    anum210

theorem okmag110 : h.Has zmag110 :=
  h.add_node (v:=pmag110) (q:=zmag110)
    (h.cons (oknum110 y) (h.cons y.hmass11 h.empty))
    (emit zmag110.slot) dmag110
    (emit_val h.input zmag110.slot (by change 1≤1 ∧ 1≤5 ∧ 1≤1 ∧ 0≤2; decide))
    amag110

theorem okmag210 : h.Has zmag210 :=
  h.add_node (v:=pmag210) (q:=zmag210)
    (h.cons (oknum210 y) (h.cons y.hmass10 (h.cons (okmag110 y) (h.cons y.hmass11 (h.cons (okmag100 y) (h.cons y.hmass21 h.empty))))))
    (emit zmag210.slot) dmag210
    (emit_val h.input zmag210.slot (by change 1≤2 ∧ 2≤5 ∧ 1≤2 ∧ 0≤2; decide))
    amag210

theorem okmag111 : h.Has zmag111 :=
  h.add_node (v:=pmag111) (q:=zmag111)
    (h.cons (oknum111 y) (h.cons y.hmass11 h.empty))
    (emit zmag111.slot) dmag111
    (emit_val h.input zmag111.slot (by change 1≤1 ∧ 1≤5 ∧ 1≤1 ∧ 1≤2; decide))
    amag111

theorem okmag112 : h.Has zmag112 :=
  h.add_node (v:=pmag112) (q:=zmag112)
    (h.cons (oknum112 y) (h.cons y.hmass11 h.empty))
    (emit zmag112.slot) dmag112
    (emit_val h.input zmag112.slot (by change 1≤1 ∧ 1≤5 ∧ 1≤1 ∧ 2≤2; decide))
    amag112

theorem okpos212 : h.Has zpos212 :=
  h.add_node (v:=ppos212) (q:=zpos212)
    (h.cons y.hk (h.cons y.hmass10 (h.cons (okvel100 y) (h.cons (okpos201 y) (h.cons y.hkS (h.cons (okpos211 y) h.empty))))))
    (emit zpos212.slot) dpos212
    (emit_val h.input zpos212.slot (by change 2≤2 ∧ 2≤5 ∧ 1≤2 ∧ 2≤2; decide))
    apos212

theorem okmag101 : h.Has zmag101 :=
  h.add_node (v:=pmag101) (q:=zmag101)
    (h.cons (oknum101 y) (h.cons y.hmass10 h.empty))
    (emit zmag101.slot) dmag101
    (emit_val h.input zmag101.slot (by change 1≤1 ∧ 1≤5 ∧ 0≤1 ∧ 1≤2; decide))
    amag101

theorem okpos221 : h.Has zpos221 :=
  h.add_node (v:=ppos221) (q:=zpos221)
    (h.cons y.hik (h.cons y.hflux10 (h.cons y.hflux11 (h.cons (okvel110 y) (h.cons (okvel100 y) (h.cons y.hflux22 (h.cons (okpos220 y) (h.cons y.hb (h.cons y.ha (h.cons (okpos210 y) (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (oknum102 y) (h.cons (oknum110 y) (h.cons (oknum111 y) (h.cons (okvel111 y) (h.cons (oknum112 y) (h.cons (okvel112 y) (h.cons (okvel101 y) (h.cons (okvel102 y) (h.cons y.hlongitudinal22 h.empty)))))))))))))))))))))
    (emit zpos221.slot) dpos221
    (emit_val h.input zpos221.slot (by change 2≤2 ∧ 2≤5 ∧ 2≤2 ∧ 1≤2; decide))
    apos221

theorem okmag102 : h.Has zmag102 :=
  h.add_node (v:=pmag102) (q:=zmag102)
    (h.cons (oknum102 y) (h.cons y.hmass10 h.empty))
    (emit zmag102.slot) dmag102
    (emit_val h.input zmag102.slot (by change 1≤1 ∧ 1≤5 ∧ 0≤1 ∧ 2≤2; decide))
    amag102

theorem okpos222 : h.Has zpos222 :=
  h.add_node (v:=ppos222) (q:=zpos222)
    (h.cons y.hk (h.cons y.hmass11 (h.cons (okvel110 y) (h.cons (okpos211 y) (h.cons y.hkS (h.cons (okpos221 y) h.empty))))))
    (emit zpos222.slot) dpos222
    (emit_val h.input zpos222.slot (by change 2≤2 ∧ 2≤5 ∧ 2≤2 ∧ 2≤2; decide))
    apos222

theorem okvel221 : h.Has zvel221 :=
  h.add_node (v:=pvel221) (q:=zvel221)
    (h.cons (okpos221 y) (h.cons y.hk (h.cons (okpos220 y) (h.cons y.htau (h.cons (okpos222 y) h.empty)))))
    (emit zvel221.slot) dvel221
    (emit_val h.input zvel221.slot (by change 1≤2 ∧ 2≤5 ∧ 2≤2 ∧ 1≤2; decide))
    avel221

theorem oknum221 : h.Has znum221 :=
  h.add_node (v:=pnum221) (q:=znum221)
    (h.cons y.hflux10 (h.cons y.hflux11 (h.cons (okvel111 y) (h.cons (okvel101 y) (h.cons y.hflux22 (h.cons (okvel221 y) (h.cons y.hb (h.cons y.ha (h.cons (okpos211 y) h.empty)))))))))
    (emit znum221.slot) dnum221
    (emit_val h.input znum221.slot (by change 1≤2 ∧ 2≤5 ∧ 2≤2 ∧ 1≤2; decide))
    anum221

theorem okmag221 : h.Has zmag221 :=
  h.add_node (v:=pmag221) (q:=zmag221)
    (h.cons (oknum221 y) (h.cons y.hmass10 (h.cons y.hmass11 (h.cons (okmag111 y) (h.cons (okmag101 y) (h.cons y.hmass22 h.empty))))))
    (emit zmag221.slot) dmag221
    (emit_val h.input zmag221.slot (by change 1≤2 ∧ 2≤5 ∧ 2≤2 ∧ 1≤2; decide))
    amag221

theorem okvel222 : h.Has zvel222 :=
  h.add_node (v:=pvel222) (q:=zvel222)
    (h.cons (okpos222 y) (h.cons y.htau (h.cons (okpos221 y) h.empty)))
    (emit zvel222.slot) dvel222
    (emit_val h.input zvel222.slot (by change 1≤2 ∧ 2≤5 ∧ 2≤2 ∧ 2≤2; decide))
    avel222

theorem oknum222 : h.Has znum222 :=
  h.add_node (v:=pnum222) (q:=znum222)
    (h.cons y.hflux10 (h.cons y.hflux11 (h.cons (okvel112 y) (h.cons (okvel102 y) (h.cons y.hflux22 (h.cons (okvel222 y) (h.cons y.hb (h.cons y.ha (h.cons (okpos212 y) h.empty)))))))))
    (emit znum222.slot) dnum222
    (emit_val h.input znum222.slot (by change 1≤2 ∧ 2≤5 ∧ 2≤2 ∧ 2≤2; decide))
    anum222

theorem okmag222 : h.Has zmag222 :=
  h.add_node (v:=pmag222) (q:=zmag222)
    (h.cons (oknum222 y) (h.cons y.hmass10 (h.cons y.hmass11 (h.cons (okmag112 y) (h.cons (okmag102 y) (h.cons y.hmass22 h.empty))))))
    (emit zmag222.slot) dmag222
    (emit_val h.input zmag222.slot (by change 1≤2 ∧ 2≤5 ∧ 2≤2 ∧ 2≤2; decide))
    amag222

theorem okvel212 : h.Has zvel212 :=
  h.add_node (v:=pvel212) (q:=zvel212)
    (h.cons (okpos212 y) (h.cons y.htau (h.cons (okpos211 y) h.empty)))
    (emit zvel212.slot) dvel212
    (emit_val h.input zvel212.slot (by change 1≤2 ∧ 2≤5 ∧ 1≤2 ∧ 2≤2; decide))
    avel212

theorem okpos202 : h.Has zpos202 :=
  h.add_node (v:=ppos202) (q:=zpos202)
    (h.cons y.hia (h.cons y.hik (h.cons (okmag110 y) (h.cons (okpos210 y) (h.cons (okmag111 y) (h.cons (okpos211 y) (h.cons (okmag112 y) (h.cons (okpos212 y) (h.cons (okmag100 y) (h.cons (okpos220 y) (h.cons (okmag101 y) (h.cons (okpos221 y) (h.cons (okmag102 y) (h.cons (okpos222 y) (h.cons (okmag221 y) (h.cons (okmag222 y) (h.cons y.hkS (h.cons y.hk (h.cons y.hflux10 (h.cons (okvel112 y) (h.cons y.hflux11 (h.cons (okvel102 y) (h.cons y.hflux21 (h.cons (okvel212 y) (h.cons y.hb (h.cons y.hmass10 (h.cons y.hmass11 (h.cons y.hmass21 (h.cons y.hrot21 h.empty)))))))))))))))))))))))))))))
    (emit zpos202.slot) dpos202
    (emit_val h.input zpos202.slot (by change 2≤2 ∧ 2≤5 ∧ 0≤2 ∧ 2≤2; decide))
    apos202

theorem okvel201 : h.Has zvel201 :=
  h.add_node (v:=pvel201) (q:=zvel201)
    (h.cons (okpos201 y) (h.cons y.hk (h.cons (okpos200 y) (h.cons y.htau (h.cons (okpos202 y) h.empty)))))
    (emit zvel201.slot) dvel201
    (emit_val h.input zvel201.slot (by change 1≤2 ∧ 2≤5 ∧ 0≤2 ∧ 1≤2; decide))
    avel201

theorem oknum201 : h.Has znum201 :=
  h.add_node (v:=pnum201) (q:=znum201)
    (h.cons y.hflux10 (h.cons (okvel101 y) (h.cons y.hflux20 (h.cons (okvel201 y) (h.cons y.hb (h.cons (okpos211 y) h.empty))))))
    (emit znum201.slot) dnum201
    (emit_val h.input znum201.slot (by change 1≤2 ∧ 2≤5 ∧ 0≤2 ∧ 1≤2; decide))
    anum201

theorem okmag201 : h.Has zmag201 :=
  h.add_node (v:=pmag201) (q:=zmag201)
    (h.cons (oknum201 y) (h.cons y.hmass10 (h.cons (okmag101 y) (h.cons y.hmass20 h.empty))))
    (emit zmag201.slot) dmag201
    (emit_val h.input zmag201.slot (by change 1≤2 ∧ 2≤5 ∧ 0≤2 ∧ 1≤2; decide))
    amag201

theorem okvel211 : h.Has zvel211 :=
  h.add_node (v:=pvel211) (q:=zvel211)
    (h.cons (okpos211 y) (h.cons y.hk (h.cons (okpos210 y) (h.cons y.htau (h.cons (okpos212 y) h.empty)))))
    (emit zvel211.slot) dvel211
    (emit_val h.input zvel211.slot (by change 1≤2 ∧ 2≤5 ∧ 1≤2 ∧ 1≤2; decide))
    avel211

theorem oknum211 : h.Has znum211 :=
  h.add_node (v:=pnum211) (q:=znum211)
    (h.cons y.hflux10 (h.cons (okvel111 y) (h.cons y.hflux11 (h.cons (okvel101 y) (h.cons y.hflux21 (h.cons (okvel211 y) (h.cons y.hb (h.cons (okpos221 y) (h.cons y.ha (h.cons (okpos201 y) h.empty))))))))))
    (emit znum211.slot) dnum211
    (emit_val h.input znum211.slot (by change 1≤2 ∧ 2≤5 ∧ 1≤2 ∧ 1≤2; decide))
    anum211

theorem okmag211 : h.Has zmag211 :=
  h.add_node (v:=pmag211) (q:=zmag211)
    (h.cons (oknum211 y) (h.cons y.hmass10 (h.cons (okmag111 y) (h.cons y.hmass11 (h.cons (okmag101 y) (h.cons y.hmass21 h.empty))))))
    (emit zmag211.slot) dmag211
    (emit_val h.input zmag211.slot (by change 1≤2 ∧ 2≤5 ∧ 1≤2 ∧ 1≤2; decide))
    amag211

theorem okvel202 : h.Has zvel202 :=
  h.add_node (v:=pvel202) (q:=zvel202)
    (h.cons (okpos202 y) (h.cons y.htau (h.cons (okpos201 y) h.empty)))
    (emit zvel202.slot) dvel202
    (emit_val h.input zvel202.slot (by change 1≤2 ∧ 2≤5 ∧ 0≤2 ∧ 2≤2; decide))
    avel202

theorem oknum202 : h.Has znum202 :=
  h.add_node (v:=pnum202) (q:=znum202)
    (h.cons y.hflux10 (h.cons (okvel102 y) (h.cons y.hflux20 (h.cons (okvel202 y) (h.cons y.hb (h.cons (okpos212 y) h.empty))))))
    (emit znum202.slot) dnum202
    (emit_val h.input znum202.slot (by change 1≤2 ∧ 2≤5 ∧ 0≤2 ∧ 2≤2; decide))
    anum202

theorem okmag202 : h.Has zmag202 :=
  h.add_node (v:=pmag202) (q:=zmag202)
    (h.cons (oknum202 y) (h.cons y.hmass10 (h.cons (okmag102 y) (h.cons y.hmass20 h.empty))))
    (emit zmag202.slot) dmag202
    (emit_val h.input zmag202.slot (by change 1≤2 ∧ 2≤5 ∧ 0≤2 ∧ 2≤2; decide))
    amag202

theorem oknum212 : h.Has znum212 :=
  h.add_node (v:=pnum212) (q:=znum212)
    (h.cons y.hflux10 (h.cons (okvel112 y) (h.cons y.hflux11 (h.cons (okvel102 y) (h.cons y.hflux21 (h.cons (okvel212 y) (h.cons y.hb (h.cons (okpos222 y) (h.cons y.ha (h.cons (okpos202 y) h.empty))))))))))
    (emit znum212.slot) dnum212
    (emit_val h.input znum212.slot (by change 1≤2 ∧ 2≤5 ∧ 1≤2 ∧ 2≤2; decide))
    anum212

theorem okmag212 : h.Has zmag212 :=
  h.add_node (v:=pmag212) (q:=zmag212)
    (h.cons (oknum212 y) (h.cons y.hmass10 (h.cons (okmag112 y) (h.cons y.hmass11 (h.cons (okmag102 y) (h.cons y.hmass21 h.empty))))))
    (emit zmag212.slot) dmag212
    (emit_val h.input zmag212.slot (by change 1≤2 ∧ 2≤5 ∧ 1≤2 ∧ 2≤2; decide))
    amag212

theorem okpos300 : h.Has zpos300 :=
  h.add_node (v:=ppos300) (q:=zpos300)
    (h.cons y.hradial30 (h.cons (oknum100 y) (h.cons (okpos200 y) (h.cons (oknum101 y) (h.cons (okpos201 y) (h.cons (oknum102 y) (h.cons (okpos202 y) (h.cons (oknum200 y) (h.cons y.hpos100 (h.cons (oknum201 y) (h.cons y.hpos101 (h.cons (oknum202 y) (h.cons y.hpos102 h.empty)))))))))))))
    (emit zpos300.slot) dpos300
    (emit_val h.input zpos300.slot (by change 2≤3 ∧ 3≤5 ∧ 0≤3 ∧ 0≤2; decide))
    apos300

theorem okpos310 : h.Has zpos310 :=
  h.add_node (v:=ppos310) (q:=zpos310)
    (h.cons y.hradial31 (h.cons (oknum100 y) (h.cons (okpos210 y) (h.cons (oknum101 y) (h.cons (okpos211 y) (h.cons (oknum102 y) (h.cons (okpos212 y) (h.cons (oknum110 y) (h.cons (okpos200 y) (h.cons (oknum111 y) (h.cons (okpos201 y) (h.cons (oknum112 y) (h.cons (okpos202 y) (h.cons (oknum200 y) (h.cons y.hpos110 (h.cons (oknum201 y) (h.cons y.hpos111 (h.cons (oknum202 y) (h.cons y.hpos112 (h.cons (oknum210 y) (h.cons y.hpos100 (h.cons (oknum211 y) (h.cons y.hpos101 (h.cons (oknum212 y) (h.cons y.hpos102 h.empty)))))))))))))))))))))))))
    (emit zpos310.slot) dpos310
    (emit_val h.input zpos310.slot (by change 2≤3 ∧ 3≤5 ∧ 1≤3 ∧ 0≤2; decide))
    apos310

theorem okpos301 : h.Has zpos301 :=
  h.add_node (v:=ppos301) (q:=zpos301)
    (h.cons y.hik (h.cons y.hflux10 (h.cons (okvel200 y) (h.cons y.hflux20 (h.cons (okvel100 y) (h.cons y.hflux30 (h.cons (okpos300 y) (h.cons y.hb (h.cons (okpos310 y) (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (okvel201 y) (h.cons (oknum102 y) (h.cons (okvel202 y) (h.cons (oknum200 y) (h.cons (oknum201 y) (h.cons (okvel101 y) (h.cons (oknum202 y) (h.cons (okvel102 y) (h.cons y.hlongitudinal30 h.empty))))))))))))))))))))
    (emit zpos301.slot) dpos301
    (emit_val h.input zpos301.slot (by change 2≤3 ∧ 3≤5 ∧ 0≤3 ∧ 1≤2; decide))
    apos301

theorem okvel220 : h.Has zvel220 :=
  h.add_node (v:=pvel220) (q:=zvel220)
    (h.cons (okpos220 y) (h.cons y.hk (h.cons (okpos221 y) h.empty)))
    (emit zvel220.slot) dvel220
    (emit_val h.input zvel220.slot (by change 1≤2 ∧ 2≤5 ∧ 2≤2 ∧ 0≤2; decide))
    avel220

theorem oknum220 : h.Has znum220 :=
  h.add_node (v:=pnum220) (q:=znum220)
    (h.cons y.hflux10 (h.cons y.hflux11 (h.cons (okvel110 y) (h.cons (okvel100 y) (h.cons y.hflux22 (h.cons (okvel220 y) (h.cons y.hb (h.cons y.ha (h.cons (okpos210 y) h.empty)))))))))
    (emit znum220.slot) dnum220
    (emit_val h.input znum220.slot (by change 1≤2 ∧ 2≤5 ∧ 2≤2 ∧ 0≤2; decide))
    anum220

theorem okmag220 : h.Has zmag220 :=
  h.add_node (v:=pmag220) (q:=zmag220)
    (h.cons (oknum220 y) (h.cons y.hmass10 (h.cons y.hmass11 (h.cons (okmag110 y) (h.cons (okmag100 y) (h.cons y.hmass22 h.empty))))))
    (emit zmag220.slot) dmag220
    (emit_val h.input zmag220.slot (by change 1≤2 ∧ 2≤5 ∧ 2≤2 ∧ 0≤2; decide))
    amag220

theorem okpos320 : h.Has zpos320 :=
  h.add_node (v:=ppos320) (q:=zpos320)
    (h.cons y.hradial32 (h.cons (oknum100 y) (h.cons (okpos220 y) (h.cons (oknum101 y) (h.cons (okpos221 y) (h.cons (oknum102 y) (h.cons (okpos222 y) (h.cons (oknum110 y) (h.cons (okpos210 y) (h.cons (oknum111 y) (h.cons (okpos211 y) (h.cons (oknum112 y) (h.cons (okpos212 y) (h.cons (okpos200 y) (h.cons (okpos201 y) (h.cons (okpos202 y) (h.cons (oknum200 y) (h.cons (oknum201 y) (h.cons (oknum202 y) (h.cons (oknum210 y) (h.cons y.hpos110 (h.cons (oknum211 y) (h.cons y.hpos111 (h.cons (oknum212 y) (h.cons y.hpos112 (h.cons (oknum220 y) (h.cons y.hpos100 (h.cons (oknum221 y) (h.cons y.hpos101 (h.cons (oknum222 y) (h.cons y.hpos102 h.empty)))))))))))))))))))))))))))))))
    (emit zpos320.slot) dpos320
    (emit_val h.input zpos320.slot (by change 2≤3 ∧ 3≤5 ∧ 2≤3 ∧ 0≤2; decide))
    apos320

theorem okpos311 : h.Has zpos311 :=
  h.add_node (v:=ppos311) (q:=zpos311)
    (h.cons y.hik (h.cons y.hflux10 (h.cons (okvel210 y) (h.cons y.hflux11 (h.cons (okvel200 y) (h.cons y.hflux20 (h.cons (okvel110 y) (h.cons y.hflux21 (h.cons (okvel100 y) (h.cons y.hflux31 (h.cons (okpos310 y) (h.cons y.hb (h.cons (okpos320 y) (h.cons y.ha (h.cons (okpos300 y) (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (okvel211 y) (h.cons (oknum102 y) (h.cons (okvel212 y) (h.cons (oknum110 y) (h.cons (oknum111 y) (h.cons (okvel201 y) (h.cons (oknum112 y) (h.cons (okvel202 y) (h.cons (oknum200 y) (h.cons (oknum201 y) (h.cons (okvel111 y) (h.cons (oknum202 y) (h.cons (okvel112 y) (h.cons (oknum210 y) (h.cons (oknum211 y) (h.cons (okvel101 y) (h.cons (oknum212 y) (h.cons (okvel102 y) (h.cons y.hlongitudinal31 h.empty))))))))))))))))))))))))))))))))))))
    (emit zpos311.slot) dpos311
    (emit_val h.input zpos311.slot (by change 2≤3 ∧ 3≤5 ∧ 1≤3 ∧ 1≤2; decide))
    apos311

theorem okarea100 : h.Has zarea100 :=
  h.add_node (v:=parea100) (q:=zarea100)
    (h.cons y.hpos101 (h.cons (okpos212 y) (h.cons y.hpos102 (h.cons (okpos211 y) (h.cons (okpos201 y) (h.cons y.hpos112 (h.cons (okpos202 y) (h.cons y.hpos111 h.empty))))))))
    (emit zarea100.slot) darea100
    (emit_val h.input zarea100.slot (by change 1≤1 ∧ 1≤3 ∧ 0≤1 ∧ 0≤2; decide))
    aarea100

theorem okarea101 : h.Has zarea101 :=
  h.add_node (v:=parea101) (q:=zarea101)
    (h.cons y.hpos102 (h.cons (okpos210 y) (h.cons y.hpos100 (h.cons (okpos212 y) (h.cons (okpos202 y) (h.cons y.hpos110 (h.cons (okpos200 y) (h.cons y.hpos112 h.empty))))))))
    (emit zarea101.slot) darea101
    (emit_val h.input zarea101.slot (by change 1≤1 ∧ 1≤3 ∧ 0≤1 ∧ 1≤2; decide))
    aarea101

theorem okarea102 : h.Has zarea102 :=
  h.add_node (v:=parea102) (q:=zarea102)
    (h.cons y.hpos100 (h.cons (okpos211 y) (h.cons y.hpos101 (h.cons (okpos210 y) (h.cons (okpos200 y) (h.cons y.hpos111 (h.cons (okpos201 y) (h.cons y.hpos110 h.empty))))))))
    (emit zarea102.slot) darea102
    (emit_val h.input zarea102.slot (by change 1≤1 ∧ 1≤3 ∧ 0≤1 ∧ 2≤2; decide))
    aarea102

theorem okpos312 : h.Has zpos312 :=
  h.add_node (v:=ppos312) (q:=zpos312)
    (h.cons y.hk (h.cons y.hmass20 (h.cons (okvel100 y) (h.cons (okarea100 y) (h.cons (okvel101 y) (h.cons (okarea101 y) (h.cons (okvel102 y) (h.cons (okarea102 y) (h.cons (okvel200 y) (h.cons (okpos201 y) (h.cons (okpos212 y) (h.cons (okpos202 y) (h.cons (okpos211 y) (h.cons (okpos301 y) (h.cons y.hkS (h.cons (okpos311 y) h.empty))))))))))))))))
    (emit zpos312.slot) dpos312
    (emit_val h.input zpos312.slot (by change 2≤3 ∧ 3≤5 ∧ 1≤3 ∧ 2≤2; decide))
    apos312

theorem okpos330 : h.Has zpos330 :=
  h.add_node (v:=ppos330) (q:=zpos330)
    (h.cons y.hradial33 (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (oknum102 y) (h.cons (oknum110 y) (h.cons (okpos220 y) (h.cons (oknum111 y) (h.cons (okpos221 y) (h.cons (oknum112 y) (h.cons (okpos222 y) (h.cons (okpos210 y) (h.cons (okpos211 y) (h.cons (okpos212 y) (h.cons (okpos200 y) (h.cons (okpos201 y) (h.cons (okpos202 y) (h.cons (oknum200 y) (h.cons (oknum201 y) (h.cons (oknum202 y) (h.cons (oknum210 y) (h.cons (oknum211 y) (h.cons (oknum212 y) (h.cons (oknum220 y) (h.cons y.hpos110 (h.cons (oknum221 y) (h.cons y.hpos111 (h.cons (oknum222 y) (h.cons y.hpos112 (h.cons y.hpos100 (h.cons y.hpos101 (h.cons y.hpos102 h.empty)))))))))))))))))))))))))))))))
    (emit zpos330.slot) dpos330
    (emit_val h.input zpos330.slot (by change 2≤3 ∧ 3≤5 ∧ 3≤3 ∧ 0≤2; decide))
    apos330

theorem okpos321 : h.Has zpos321 :=
  h.add_node (v:=ppos321) (q:=zpos321)
    (h.cons y.hik (h.cons y.hflux10 (h.cons (okvel220 y) (h.cons y.hflux11 (h.cons (okvel210 y) (h.cons (okvel200 y) (h.cons y.hflux20 (h.cons y.hflux21 (h.cons (okvel110 y) (h.cons y.hflux22 (h.cons (okvel100 y) (h.cons y.hflux32 (h.cons (okpos320 y) (h.cons y.hb (h.cons (okpos330 y) (h.cons y.ha (h.cons (okpos310 y) (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (okvel221 y) (h.cons (oknum102 y) (h.cons (okvel222 y) (h.cons (oknum110 y) (h.cons (oknum111 y) (h.cons (okvel211 y) (h.cons (oknum112 y) (h.cons (okvel212 y) (h.cons (okvel201 y) (h.cons (okvel202 y) (h.cons (oknum200 y) (h.cons (oknum201 y) (h.cons (oknum202 y) (h.cons (oknum210 y) (h.cons (oknum211 y) (h.cons (okvel111 y) (h.cons (oknum212 y) (h.cons (okvel112 y) (h.cons (oknum220 y) (h.cons (oknum221 y) (h.cons (okvel101 y) (h.cons (oknum222 y) (h.cons (okvel102 y) (h.cons y.hlongitudinal32 h.empty)))))))))))))))))))))))))))))))))))))))))))
    (emit zpos321.slot) dpos321
    (emit_val h.input zpos321.slot (by change 2≤3 ∧ 3≤5 ∧ 2≤3 ∧ 1≤2; decide))
    apos321

theorem okarea110 : h.Has zarea110 :=
  h.add_node (v:=parea110) (q:=zarea110)
    (h.cons y.hpos101 (h.cons (okpos222 y) (h.cons y.hpos102 (h.cons (okpos221 y) (h.cons (okpos212 y) (h.cons (okpos211 y) (h.cons (okpos201 y) (h.cons (okpos202 y) (h.cons y.hpos112 (h.cons y.hpos111 h.empty))))))))))
    (emit zarea110.slot) darea110
    (emit_val h.input zarea110.slot (by change 1≤1 ∧ 1≤3 ∧ 1≤1 ∧ 0≤2; decide))
    aarea110

theorem okarea111 : h.Has zarea111 :=
  h.add_node (v:=parea111) (q:=zarea111)
    (h.cons y.hpos102 (h.cons (okpos220 y) (h.cons y.hpos100 (h.cons (okpos222 y) (h.cons (okpos210 y) (h.cons (okpos212 y) (h.cons (okpos202 y) (h.cons (okpos200 y) (h.cons y.hpos110 (h.cons y.hpos112 h.empty))))))))))
    (emit zarea111.slot) darea111
    (emit_val h.input zarea111.slot (by change 1≤1 ∧ 1≤3 ∧ 1≤1 ∧ 1≤2; decide))
    aarea111

theorem okarea112 : h.Has zarea112 :=
  h.add_node (v:=parea112) (q:=zarea112)
    (h.cons y.hpos100 (h.cons (okpos221 y) (h.cons y.hpos101 (h.cons (okpos220 y) (h.cons (okpos211 y) (h.cons (okpos210 y) (h.cons (okpos200 y) (h.cons (okpos201 y) (h.cons y.hpos111 (h.cons y.hpos110 h.empty))))))))))
    (emit zarea112.slot) darea112
    (emit_val h.input zarea112.slot (by change 1≤1 ∧ 1≤3 ∧ 1≤1 ∧ 2≤2; decide))
    aarea112

theorem okpos322 : h.Has zpos322 :=
  h.add_node (v:=ppos322) (q:=zpos322)
    (h.cons y.hk (h.cons y.hmass21 (h.cons (okvel100 y) (h.cons (okarea110 y) (h.cons (okvel101 y) (h.cons (okarea111 y) (h.cons (okvel102 y) (h.cons (okarea112 y) (h.cons (okvel110 y) (h.cons (okarea100 y) (h.cons (okvel111 y) (h.cons (okarea101 y) (h.cons (okvel112 y) (h.cons (okarea102 y) (h.cons (okvel210 y) (h.cons (okpos201 y) (h.cons (okpos222 y) (h.cons (okpos202 y) (h.cons (okpos221 y) (h.cons (okpos211 y) (h.cons (okpos212 y) (h.cons (okpos311 y) (h.cons y.hkS (h.cons (okpos321 y) h.empty))))))))))))))))))))))))
    (emit zpos322.slot) dpos322
    (emit_val h.input zpos322.slot (by change 2≤3 ∧ 3≤5 ∧ 2≤3 ∧ 2≤2; decide))
    apos322

theorem okvel321 : h.Has zvel321 :=
  h.add_node (v:=pvel321) (q:=zvel321)
    (h.cons (okpos321 y) (h.cons y.hk (h.cons (okpos320 y) (h.cons y.htau (h.cons (okpos322 y) h.empty)))))
    (emit zvel321.slot) dvel321
    (emit_val h.input zvel321.slot (by change 1≤3 ∧ 3≤5 ∧ 2≤3 ∧ 1≤2; decide))
    avel321

theorem okpos331 : h.Has zpos331 :=
  h.add_node (v:=ppos331) (q:=zpos331)
    (h.cons y.hik (h.cons y.hflux10 (h.cons y.hflux11 (h.cons (okvel220 y) (h.cons (okvel210 y) (h.cons (okvel200 y) (h.cons y.hflux20 (h.cons y.hflux21 (h.cons y.hflux22 (h.cons (okvel110 y) (h.cons (okvel100 y) (h.cons y.hflux33 (h.cons (okpos330 y) (h.cons y.hb (h.cons y.ha (h.cons (okpos320 y) (h.cons (oknum100 y) (h.cons (oknum101 y) (h.cons (oknum102 y) (h.cons (oknum110 y) (h.cons (oknum111 y) (h.cons (okvel221 y) (h.cons (oknum112 y) (h.cons (okvel222 y) (h.cons (okvel211 y) (h.cons (okvel212 y) (h.cons (okvel201 y) (h.cons (okvel202 y) (h.cons (oknum200 y) (h.cons (oknum201 y) (h.cons (oknum202 y) (h.cons (oknum210 y) (h.cons (oknum211 y) (h.cons (oknum212 y) (h.cons (oknum220 y) (h.cons (oknum221 y) (h.cons (okvel111 y) (h.cons (oknum222 y) (h.cons (okvel112 y) (h.cons (okvel101 y) (h.cons (okvel102 y) (h.cons y.hlongitudinal33 h.empty))))))))))))))))))))))))))))))))))))))))))
    (emit zpos331.slot) dpos331
    (emit_val h.input zpos331.slot (by change 2≤3 ∧ 3≤5 ∧ 3≤3 ∧ 1≤2; decide))
    apos331

theorem oknum321 : h.Has znum321 :=
  h.add_node (v:=pnum321) (q:=znum321)
    (h.cons y.hflux10 (h.cons (okvel221 y) (h.cons y.hflux11 (h.cons (okvel211 y) (h.cons (okvel201 y) (h.cons y.hflux20 (h.cons y.hflux21 (h.cons (okvel111 y) (h.cons y.hflux22 (h.cons (okvel101 y) (h.cons y.hflux32 (h.cons (okvel321 y) (h.cons y.hb (h.cons (okpos331 y) (h.cons y.ha (h.cons (okpos311 y) h.empty))))))))))))))))
    (emit znum321.slot) dnum321
    (emit_val h.input znum321.slot (by change 1≤3 ∧ 3≤5 ∧ 2≤3 ∧ 1≤2; decide))
    anum321

theorem okmag321 : h.Has zmag321 :=
  h.add_node (v:=pmag321) (q:=zmag321)
    (h.cons (oknum321 y) (h.cons y.hmass10 (h.cons (okmag221 y) (h.cons y.hmass11 (h.cons (okmag211 y) (h.cons (okmag201 y) (h.cons y.hmass20 (h.cons y.hmass21 (h.cons (okmag111 y) (h.cons y.hmass22 (h.cons (okmag101 y) (h.cons y.hmass32 h.empty))))))))))))
    (emit zmag321.slot) dmag321
    (emit_val h.input zmag321.slot (by change 1≤3 ∧ 3≤5 ∧ 2≤3 ∧ 1≤2; decide))
    amag321

end QSR.Integration.LiveSx.StepGp.UpperGr
