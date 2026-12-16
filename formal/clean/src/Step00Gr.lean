import BaseGr
import Emit0al
noncomputable section
namespace QSR.Integration.LiveSx.StepGp.UpperGr
open QSR.Target QSR.LocalJet Ord.AxisField.Lower.PackT
set_option maxHeartbeats 1100000000
set_option maxRecDepth 240000
set_option synthInstance.maxHeartbeats 260000
noncomputable def zvel100 : Node := ⟨(.vel 1 0 0), ⟨0,-5,⟨true,0,0,1,(.node 0 (-1) .nil)⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pvel100 : List Node := [zpos100, zk, zpos101]
noncomputable def dvel100 : Data := ⟨true,0,0,1,.nil⟩
theorem avel100 : zvel100.frame.check (run pvel100 (emit zvel100.slot)) dvel100=true := by decide +kernel

noncomputable def znum100 : Node := ⟨(.num 1 0 0), ⟨-5,-5,⟨true,0,0,1,.nil⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pnum100 : List Node := [zflux10, zvel100, zb, zpos110]
noncomputable def dnum100 : Data := ⟨true,0,0,1,.nil⟩
theorem anum100 : znum100.frame.check (run pnum100 (emit znum100.slot)) dnum100=true := by decide +kernel

noncomputable def zvel101 : Node := ⟨(.vel 1 0 1), ⟨1,-6,⟨true,0,0,1,.nil⟩,⟨true,3,2,4,(.node 281474976710659 (1) (.node 1208925819614633469673475 (-2) .nil))⟩⟩⟩
noncomputable def pvel101 : List Node := [zpos101, zk, zpos100, ztau, zpos102]
noncomputable def dvel101 : Data := ⟨true,0,0,1,.nil⟩
theorem avel101 : zvel101.frame.check (run pvel101 (emit zvel101.slot)) dvel101=true := by decide +kernel

noncomputable def znum101 : Node := ⟨(.num 1 0 1), ⟨1,-6,⟨true,0,0,1,.nil⟩,⟨true,3,2,4,(.node 281474976710659 (1) (.node 1208925819614633469673475 (-2) .nil))⟩⟩⟩
noncomputable def pnum101 : List Node := [zflux10, zvel101, zb, zpos111]
noncomputable def dnum101 : Data := ⟨true,0,0,1,.nil⟩
theorem anum101 : znum101.frame.check (run pnum101 (emit znum101.slot)) dnum101=true := by decide +kernel

noncomputable def zvel102 : Node := ⟨(.vel 1 0 2), ⟨1,-6,⟨true,2,1,4,(.node 281474976710656 (-1) (.node 18446744078004518914 (-2) (.node 1208925819614633469673472 (2) .nil)))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pvel102 : List Node := [zpos102, ztau, zpos101]
noncomputable def dvel102 : Data := ⟨true,2,1,2,(.node 2 (1) .nil)⟩
theorem avel102 : zvel102.frame.check (run pvel102 (emit zvel102.slot)) dvel102=true := by decide +kernel

noncomputable def znum102 : Node := ⟨(.num 1 0 2), ⟨1,-6,⟨true,2,1,4,(.node 281474976710656 (-1) (.node 18446744078004518914 (2) (.node 1208925819614633469673472 (2) .nil)))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pnum102 : List Node := [zflux10, zvel102, zb, zpos112]
noncomputable def dnum102 : Data := ⟨true,0,0,1,.nil⟩
theorem anum102 : znum102.frame.check (run pnum102 (emit znum102.slot)) dnum102=true := by decide +kernel

noncomputable def zpos200 : Node := ⟨(.pos 2 0 0), ⟨2,-5,⟨true,0,0,1,.nil⟩,⟨true,3,1,4,(.node 18446744073709551619 (-1) .nil)⟩⟩⟩
noncomputable def ppos200 : List Node := [zradial20, znum100, zpos100, znum101, zpos101, znum102, zpos102]
noncomputable def dpos200 : Data := ⟨true,0,0,1,.nil⟩
theorem apos200 : zpos200.frame.check (run ppos200 (emit zpos200.slot)) dpos200=true := by decide +kernel

noncomputable def zvel110 : Node := ⟨(.vel 1 1 0), ⟨-5,-5,⟨true,0,0,1,.nil⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pvel110 : List Node := [zpos110, zk, zpos111]
noncomputable def dvel110 : Data := ⟨true,0,0,1,.nil⟩
theorem avel110 : zvel110.frame.check (run pvel110 (emit zvel110.slot)) dvel110=true := by decide +kernel

noncomputable def znum110 : Node := ⟨(.num 1 1 0), ⟨-5,-5,⟨true,0,0,1,.nil⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pnum110 : List Node := [zflux11, zvel110, zb, za, zpos100]
noncomputable def dnum110 : Data := ⟨true,0,0,1,.nil⟩
theorem anum110 : znum110.frame.check (run pnum110 (emit znum110.slot)) dnum110=true := by decide +kernel

noncomputable def zvel111 : Node := ⟨(.vel 1 1 1), ⟨1,-6,⟨true,2,1,4,(.node 8589934592 (2) (.node 281474976710658 (1) (.node 1208925819614633469673474 (-2) .nil)))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pvel111 : List Node := [zpos111, zk, zpos110, ztau, zpos112]
noncomputable def dvel111 : Data := ⟨true,0,0,1,.nil⟩
theorem avel111 : zvel111.frame.check (run pvel111 (emit zvel111.slot)) dvel111=true := by decide +kernel

noncomputable def znum111 : Node := ⟨(.num 1 1 1), ⟨1,-6,⟨true,2,1,4,(.node 8589934592 (-2) (.node 281474976710658 (1) (.node 1208925819614633469673474 (-2) .nil)))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pnum111 : List Node := [zflux11, zvel111, zb, za, zpos101]
noncomputable def dnum111 : Data := ⟨true,0,0,1,.nil⟩
theorem anum111 : znum111.frame.check (run pnum111 (emit znum111.slot)) dnum111=true := by decide +kernel

noncomputable def zvel112 : Node := ⟨(.vel 1 1 2), ⟨1,-6,⟨true,0,0,1,.nil⟩,⟨true,1,0,2,(.node 1 (1) .nil)⟩⟩⟩
noncomputable def pvel112 : List Node := [zpos112, ztau, zpos111]
noncomputable def dvel112 : Data := ⟨true,0,0,1,.nil⟩
theorem avel112 : zvel112.frame.check (run pvel112 (emit zvel112.slot)) dvel112=true := by decide +kernel

noncomputable def znum112 : Node := ⟨(.num 1 1 2), ⟨1,-6,⟨true,0,0,1,.nil⟩,⟨true,1,0,2,(.node 1 (-1) .nil)⟩⟩⟩
noncomputable def pnum112 : List Node := [zflux11, zvel112, zb, za, zpos102]
noncomputable def dnum112 : Data := ⟨true,0,0,1,.nil⟩
theorem anum112 : znum112.frame.check (run pnum112 (emit znum112.slot)) dnum112=true := by decide +kernel

noncomputable def zpos210 : Node := ⟨(.pos 2 1 0), ⟨2,-5,⟨true,3,1,4,(.node 281474976710657 (1) (.node 18446744078004518915 (-2) .nil))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def ppos210 : List Node := [zradial21, znum100, zpos110, znum101, zpos111, znum102, zpos112, znum110, zpos100, znum111, zpos101, znum112, zpos102]
noncomputable def dpos210 : Data := ⟨true,3,1,4,(.node 3 (1) .nil)⟩
theorem apos210 : zpos210.frame.check (run ppos210 (emit zpos210.slot)) dpos210=true := by decide +kernel

noncomputable def zpos201 : Node := ⟨(.pos 2 0 1), ⟨1,-6,⟨true,5,4,32,(.node 844424930131971 (1) (.node 18447307027957940229 (-1) (.node 36893488164598972421 (-4) (.node 1208925820177583423094787 (-4) (.node 1208944266640186450903045 (4) (.node 2417851639510741916057603 (4) (.node 2417870085973344943865861 (-4) (.node 340282366920938463481821351518362664963 (16) .nil))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def ppos201 : List Node := [zik, zflux10, zvel100, zflux20, zpos200, zb, zpos210, znum100, znum101, zvel101, znum102, zvel102, zlongitudinal20]
noncomputable def dpos201 : Data := ⟨true,5,4,32,(.node 562949953421317 (1) (.node 18446744086594453509 (-8) (.node 1208925819896108446384133 (-4) (.node 2417851639229266939346949 (4) .nil))))⟩
theorem apos201 : zpos201.frame.check (run ppos201 (emit zpos201.slot)) dpos201=true := by decide +kernel

noncomputable def zvel200 : Node := ⟨(.vel 2 0 0), ⟨2,-3,⟨true,6,4,32,(.node 844424930131972 (-1) (.node 18447025561571164164 (-4) (.node 18447307027957940230 (1) (.node 36893488164598972422 (12) (.node 1208925820177583423094788 (4) (.node 1208944266640186450903046 (-4) (.node 2417851639510741916057604 (-4) (.node 2417870085973344943865862 (4) (.node 340282366920938463481821351518362664964 (-16) .nil)))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pvel200 : List Node := [zpos200, zk, zpos201]
noncomputable def dvel200 : Data := ⟨true,3,1,4,(.node 18446744073709551619 (-1) .nil)⟩
theorem avel200 : zvel200.frame.check (run pvel200 (emit zvel200.slot)) dvel200=true := by decide +kernel

noncomputable def znum200 : Node := ⟨(.num 2 0 0), ⟨2,-3,⟨true,6,4,32,(.node 844424930131972 (-1) (.node 18447025561571164164 (4) (.node 18447307027957940230 (1) (.node 36893488164598972422 (-4) (.node 1208925820177583423094788 (4) (.node 1208944266640186450903046 (-4) (.node 2417851639510741916057604 (-4) (.node 2417870085973344943865862 (4) (.node 340282366920938463481821351518362664964 (16) (.node 1461501637330902918203684832716283019673112412164 (32) .nil))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pnum200 : List Node := [zflux10, zvel100, zflux20, zvel200, zb, zpos210]
noncomputable def dnum200 : Data := ⟨true,0,0,1,.nil⟩
theorem anum200 : znum200.frame.check (run pnum200 (emit znum200.slot)) dnum200=true := by decide +kernel

noncomputable def zmag100 : Node := ⟨(.mag 1 0 0), ⟨0,-5,⟨true,0,0,1,(.node 0 (1) .nil)⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pmag100 : List Node := [znum100, zmass10]
noncomputable def dmag100 : Data := ⟨true,0,0,1,.nil⟩
theorem amag100 : zmag100.frame.check (run pmag100 (emit zmag100.slot)) dmag100=true := by decide +kernel

noncomputable def zmag200 : Node := ⟨(.mag 2 0 0), ⟨2,-3,⟨true,6,4,32,(.node 17179869188 (32) (.node 844424930131972 (-1) (.node 18447025561571164164 (4) (.node 18447307027957940230 (1) (.node 36893488164598972422 (-4) (.node 1208925820177583423094788 (4) (.node 1208944266640186450903046 (-4) (.node 2417851639510741916057604 (-4) (.node 2417870085973344943865862 (4) (.node 340282366920938463481821351518362664964 (16) (.node 1461501637330902918203684832716283019673112412164 (32) (.node 95780971304118053647396689196894323976171212316344324 (-32) .nil))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pmag200 : List Node := [znum200, zmass10, zmag100, zmass20]
noncomputable def dmag200 : Data := ⟨true,0,0,1,.nil⟩
theorem amag200 : zmag200.frame.check (run pmag200 (emit zmag200.slot)) dmag200=true := by decide +kernel

noncomputable def zpos220 : Node := ⟨(.pos 2 2 0), ⟨2,-5,⟨true,0,0,1,.nil⟩,⟨true,2,0,4,(.node 2 (1) .nil)⟩⟩⟩
noncomputable def ppos220 : List Node := [zradial22, znum100, znum101, znum102, znum110, zpos110, znum111, zpos111, znum112, zpos112, zpos100, zpos101, zpos102]
noncomputable def dpos220 : Data := ⟨true,0,0,1,.nil⟩
theorem apos220 : zpos220.frame.check (run ppos220 (emit zpos220.slot)) dpos220=true := by decide +kernel

noncomputable def zpos211 : Node := ⟨(.pos 2 1 1), ⟨1,-6,⟨true,0,0,1,.nil⟩,⟨true,4,3,16,(.node 562949953421316 (1) (.node 18446744086594453508 (4) (.node 1208925819896108446384132 (-4) (.node 2417851639229266939346948 (4) .nil))))⟩⟩⟩
noncomputable def ppos211 : List Node := [zik, zflux10, zvel110, zflux11, zvel100, zflux21, zpos210, zb, zpos220, za, zpos200, znum100, znum101, zvel111, znum102, zvel112, znum110, znum111, zvel101, znum112, zvel102, zlongitudinal21]
noncomputable def dpos211 : Data := ⟨true,0,0,1,.nil⟩
theorem apos211 : zpos211.frame.check (run ppos211 (emit zpos211.slot)) dpos211=true := by decide +kernel

noncomputable def zvel210 : Node := ⟨(.vel 2 1 0), ⟨2,-3,⟨true,0,0,1,.nil⟩,⟨true,5,3,16,(.node 562949953421317 (-1) (.node 18446744086594453509 (-12) (.node 1208925819896108446384133 (4) (.node 2417851639229266939346949 (-4) .nil))))⟩⟩⟩
noncomputable def pvel210 : List Node := [zpos210, zk, zpos211]
noncomputable def dvel210 : Data := ⟨true,0,0,1,.nil⟩
theorem avel210 : zvel210.frame.check (run pvel210 (emit zvel210.slot)) dvel210=true := by decide +kernel

noncomputable def znum210 : Node := ⟨(.num 2 1 0), ⟨2,-3,⟨true,1,0,1,(.node 6277101735386680763835789423207666416102355444464034512896 (1) .nil)⟩,⟨true,5,3,16,(.node 562949953421317 (-1) (.node 18446744086594453509 (4) (.node 1208925819896108446384133 (4) (.node 2417851639229266939346949 (-4) .nil))))⟩⟩⟩
noncomputable def pnum210 : List Node := [zflux10, zvel110, zflux11, zvel100, zflux21, zvel210, zb, zpos220, za, zpos200]
noncomputable def dnum210 : Data := ⟨true,0,0,1,.nil⟩
theorem anum210 : znum210.frame.check (run pnum210 (emit znum210.slot)) dnum210=true := by decide +kernel

noncomputable def zmag110 : Node := ⟨(.mag 1 1 0), ⟨-5,-5,⟨true,0,0,1,.nil⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pmag110 : List Node := [znum110, zmass11]
noncomputable def dmag110 : Data := ⟨true,0,0,1,.nil⟩
theorem amag110 : zmag110.frame.check (run pmag110 (emit zmag110.slot)) dmag110=true := by decide +kernel

noncomputable def zmag210 : Node := ⟨(.mag 2 1 0), ⟨2,-3,⟨true,1,0,1,(.node 6277101735386680763835789423207666416102355444464034512896 (1) (.node 411376139330301510538742295639337626245683966408394965837152256 (-1) .nil))⟩,⟨true,5,3,16,(.node 562949953421317 (-1) (.node 18446744086594453509 (4) (.node 1208925819896108446384133 (4) (.node 2417851639229266939346949 (-4) .nil))))⟩⟩⟩
noncomputable def pmag210 : List Node := [znum210, zmass10, zmag110, zmass11, zmag100, zmass21]
noncomputable def dmag210 : Data := ⟨true,0,0,1,.nil⟩
theorem amag210 : zmag210.frame.check (run pmag210 (emit zmag210.slot)) dmag210=true := by decide +kernel

noncomputable def zmag111 : Node := ⟨(.mag 1 1 1), ⟨1,-4,⟨true,2,1,4,(.node 8589934592 (-2) (.node 281474976710658 (1) (.node 1208925819614633469673474 (-2) .nil)))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pmag111 : List Node := [znum111, zmass11]
noncomputable def dmag111 : Data := ⟨true,0,0,1,.nil⟩
theorem amag111 : zmag111.frame.check (run pmag111 (emit zmag111.slot)) dmag111=true := by decide +kernel

noncomputable def zmag112 : Node := ⟨(.mag 1 1 2), ⟨1,-4,⟨true,0,0,1,.nil⟩,⟨true,1,0,2,(.node 1 (-1) .nil)⟩⟩⟩
noncomputable def pmag112 : List Node := [znum112, zmass11]
noncomputable def dmag112 : Data := ⟨true,0,0,1,.nil⟩
theorem amag112 : zmag112.frame.check (run pmag112 (emit zmag112.slot)) dmag112=true := by decide +kernel

noncomputable def zpos212 : Node := ⟨(.pos 2 1 2), ⟨1,-4,⟨true,3,2,16,(.node 562949953421313 (-1) (.node 18446744086594453505 (-4) (.node 18447025552981229571 (4) (.node 1208925819896108446384129 (4) (.node 2417851639229266939346945 (-4) (.node 340282366920938463481821351509772730371 (-16) .nil))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def ppos212 : List Node := [zk, zmass10, zvel100, zpos201, zkS, zpos211]
noncomputable def dpos212 : Data := ⟨true,7,4,16,(.node 562949953421319 (1) (.node 18446744086594453511 (4) (.node 1208925819896108446384135 (-4) (.node 2417851639229266939346951 (4) .nil))))⟩
theorem apos212 : zpos212.frame.check (run ppos212 (emit zpos212.slot)) dpos212=true := by decide +kernel

noncomputable def zmag101 : Node := ⟨(.mag 1 0 1), ⟨1,-4,⟨true,0,0,1,.nil⟩,⟨true,3,2,4,(.node 281474976710659 (1) (.node 1208925819614633469673475 (-2) .nil))⟩⟩⟩
noncomputable def pmag101 : List Node := [znum101, zmass10]
noncomputable def dmag101 : Data := ⟨true,0,0,1,.nil⟩
theorem amag101 : zmag101.frame.check (run pmag101 (emit zmag101.slot)) dmag101=true := by decide +kernel

noncomputable def zpos221 : Node := ⟨(.pos 2 2 1), ⟨1,-6,⟨true,3,2,32,(.node 281483566645249 (-4) (.node 562949953421315 (1) (.node 18446744086594453507 (4) (.node 1208925819896108446384131 (-4) (.node 2417851639229266939346947 (4) (.node 340282366920938463463374607440358146049 (16) .nil))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def ppos221 : List Node := [zik, zflux10, zflux11, zvel110, zvel100, zflux22, zpos220, zb, za, zpos210, znum100, znum101, znum102, znum110, znum111, zvel111, znum112, zvel112, zvel101, zvel102, zlongitudinal22]
noncomputable def dpos221 : Data := ⟨true,1,0,8,(.node 1 (1) .nil)⟩
theorem apos221 : zpos221.frame.check (run ppos221 (emit zpos221.slot)) dpos221=true := by decide +kernel

noncomputable def zmag102 : Node := ⟨(.mag 1 0 2), ⟨1,-4,⟨true,2,1,4,(.node 281474976710656 (-1) (.node 18446744078004518914 (2) (.node 1208925819614633469673472 (2) .nil)))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pmag102 : List Node := [znum102, zmass10]
noncomputable def dmag102 : Data := ⟨true,0,0,1,.nil⟩
theorem amag102 : zmag102.frame.check (run pmag102 (emit zmag102.slot)) dmag102=true := by decide +kernel

noncomputable def zpos222 : Node := ⟨(.pos 2 2 2), ⟨1,-4,⟨true,0,0,1,.nil⟩,⟨true,2,1,8,(.node 281474976710658 (-1) (.node 340282366920938463463374607431768211458 (4) .nil))⟩⟩⟩
noncomputable def ppos222 : List Node := [zk, zmass11, zvel110, zpos211, zkS, zpos221]
noncomputable def dpos222 : Data := ⟨true,0,0,1,.nil⟩
theorem apos222 : zpos222.frame.check (run ppos222 (emit zpos222.slot)) dpos222=true := by decide +kernel

noncomputable def zvel221 : Node := ⟨(.vel 2 2 1), ⟨3,-4,⟨true,0,0,1,.nil⟩,⟨true,5,2,64,(.node 8589934597 (16) (.node 562949953421315 (-1) (.node 18446744086594453507 (4) (.node 2417851639229266939346947 (4) (.node 340282366920938463463374888906744922115 (8) (.node 340282366920939672389194222065237884931 (-16) .nil))))))⟩⟩⟩
noncomputable def pvel221 : List Node := [zpos221, zk, zpos220, ztau, zpos222]
noncomputable def dvel221 : Data := ⟨true,0,0,1,.nil⟩
theorem avel221 : zvel221.frame.check (run pvel221 (emit zvel221.slot)) dvel221=true := by decide +kernel

noncomputable def znum221 : Node := ⟨(.num 2 2 1), ⟨3,-4,⟨true,0,0,1,.nil⟩,⟨true,5,2,64,(.node 8589934597 (16) (.node 562949953421315 (-5) (.node 18446744086594453507 (-12) (.node 1208925819896108446384131 (16) (.node 2417851639229266939346947 (-12) (.node 340282366920938463463374888906744922115 (8) (.node 340282366920939672389194222065237884931 (-16) .nil)))))))⟩⟩⟩
noncomputable def pnum221 : List Node := [zflux10, zflux11, zvel111, zvel101, zflux22, zvel221, zb, za, zpos211]
noncomputable def dnum221 : Data := ⟨true,0,0,1,.nil⟩
theorem anum221 : znum221.frame.check (run pnum221 (emit znum221.slot)) dnum221=true := by decide +kernel

noncomputable def zmag221 : Node := ⟨(.mag 2 2 1), ⟨3,-2,⟨true,0,0,1,.nil⟩,⟨true,5,2,64,(.node 8589934597 (16) (.node 562949953421315 (-5) (.node 18446744086594453507 (-12) (.node 1208925819896108446384131 (16) (.node 2417851639229266939346947 (-12) (.node 340282366920938463463374888906744922115 (8) (.node 340282366920939672389194222065237884931 (-16) .nil)))))))⟩⟩⟩
noncomputable def pmag221 : List Node := [znum221, zmass10, zmass11, zmag111, zmag101, zmass22]
noncomputable def dmag221 : Data := ⟨true,0,0,1,.nil⟩
theorem amag221 : zmag221.frame.check (run pmag221 (emit zmag221.slot)) dmag221=true := by decide +kernel

noncomputable def zvel222 : Node := ⟨(.vel 2 2 2), ⟨1,-4,⟨true,5,3,128,(.node 562958543355906 (2) (.node 844424930131972 (-1) (.node 18446744095184388098 (-8) (.node 18447025561571164164 (4) (.node 1208925820177583423094788 (6) (.node 1208944266358720064126980 (8) (.node 2417851639229275529281538 (-8) (.node 2417851639510741916057604 (-12) (.node 3626777458843900409020420 (8) (.node 340282366920938463463374888915334856706 (-16) (.node 340282366920938463481821351518362664964 (-32) (.node 340282366920939672389194222073827819522 (32) .nil))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pvel222 : List Node := [zpos222, ztau, zpos221]
noncomputable def dvel222 : Data := ⟨true,2,1,16,(.node 281474976710658 (-1) (.node 340282366920938463463374607431768211458 (4) .nil))⟩
theorem avel222 : zvel222.frame.check (run pvel222 (emit zvel222.slot)) dvel222=true := by decide +kernel

noncomputable def znum222 : Node := ⟨(.num 2 2 2), ⟨1,-4,⟨true,5,3,128,(.node 562958543355906 (10) (.node 844424930131972 (-1) (.node 18446744095184388098 (24) (.node 18447025561571164164 (-28) (.node 1208925819896117036318722 (-32) (.node 1208925820177583423094788 (6) (.node 1208944266358720064126980 (8) (.node 2417851639229275529281538 (24) (.node 2417851639510741916057604 (-12) (.node 3626777458843900409020420 (8) (.node 340282366920938463463374888915334856706 (-16) (.node 340282366920938463481821351518362664964 (96) (.node 340282366920939672389194222073827819522 (32) .nil)))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pnum222 : List Node := [zflux10, zflux11, zvel112, zvel102, zflux22, zvel222, zb, za, zpos212]
noncomputable def dnum222 : Data := ⟨true,0,0,1,.nil⟩
theorem anum222 : znum222.frame.check (run pnum222 (emit znum222.slot)) dnum222=true := by decide +kernel

noncomputable def zmag222 : Node := ⟨(.mag 2 2 2), ⟨1,-4,⟨true,5,3,128,(.node 562958543355906 (10) (.node 844424930131972 (-1) (.node 18446744095184388098 (24) (.node 18447025561571164164 (-28) (.node 1208925819896117036318722 (-32) (.node 1208925820177583423094788 (6) (.node 1208944266358720064126980 (8) (.node 2417851639229275529281538 (24) (.node 2417851639510741916057604 (-12) (.node 3626777458843900409020420 (8) (.node 340282366920938463463374888915334856706 (-16) (.node 340282366920938463481821351518362664964 (96) (.node 340282366920939672389194222073827819522 (32) .nil)))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pmag222 : List Node := [znum222, zmass10, zmass11, zmag112, zmag102, zmass22]
noncomputable def dmag222 : Data := ⟨true,0,0,1,.nil⟩
theorem amag222 : zmag222.frame.check (run pmag222 (emit zmag222.slot)) dmag222=true := by decide +kernel

noncomputable def zvel212 : Node := ⟨(.vel 2 1 2), ⟨1,-4,⟨true,0,0,1,.nil⟩,⟨true,5,4,64,(.node 844424930131973 (-1) (.node 18447025561571164165 (4) (.node 1208925820177583423094789 (6) (.node 1208944266358720064126981 (8) (.node 2417851639510741916057605 (-12) (.node 3626777458843900409020421 (8) (.node 340282366920938463481821351518362664965 (-32) .nil)))))))⟩⟩⟩
noncomputable def pvel212 : List Node := [zpos212, ztau, zpos211]
noncomputable def dvel212 : Data := ⟨true,0,0,1,.nil⟩
theorem avel212 : zvel212.frame.check (run pvel212 (emit zvel212.slot)) dvel212=true := by decide +kernel

noncomputable def zpos202 : Node := ⟨(.pos 2 0 2), ⟨1,-4,⟨true,0,0,1,.nil⟩,⟨true,3,2,8,(.node 18447025548686262275 (1) (.node 340282366920938463481821351505477763075 (-4) .nil))⟩⟩⟩
noncomputable def ppos202 : List Node := [zia, zik, zmag110, zpos210, zmag111, zpos211, zmag112, zpos212, zmag100, zpos220, zmag101, zpos221, zmag102, zpos222, zmag221, zmag222, zkS, zk, zflux10, zvel112, zflux11, zvel102, zflux21, zvel212, zb, zmass10, zmass11, zmass21, zrot21]
noncomputable def dpos202 : Data := ⟨true,0,0,1,.nil⟩
theorem apos202 : zpos202.frame.check (run ppos202 (emit zpos202.slot)) dpos202=true := by decide +kernel

noncomputable def zvel201 : Node := ⟨(.vel 2 0 1), ⟨3,-4,⟨true,0,0,1,.nil⟩,⟨true,7,4,64,(.node 844424930131971 (-1) (.node 18446744086594453511 (-16) (.node 18447025561571164163 (4) (.node 18447307027957940229 (1) (.node 36893488164598972421 (-4) (.node 1208925820177583423094787 (4) (.node 2417851639510741916057603 (-4) (.node 2417870085973344943865861 (-4) (.node 340282366920938463481821351518362664963 (-32) (.node 340282366920938463481821632984749441029 (-8) (.node 340282366920939672407640966143242403845 (16) .nil)))))))))))⟩⟩⟩
noncomputable def pvel201 : List Node := [zpos201, zk, zpos200, ztau, zpos202]
noncomputable def dvel201 : Data := ⟨true,0,0,1,.nil⟩
theorem avel201 : zvel201.frame.check (run pvel201 (emit zvel201.slot)) dvel201=true := by decide +kernel

noncomputable def znum201 : Node := ⟨(.num 2 0 1), ⟨3,-4,⟨true,0,0,1,.nil⟩,⟨true,7,4,64,(.node 281483566645253 (16) (.node 844424930131971 (-1) (.node 18446744086594453511 (-16) (.node 18447025561571164163 (4) (.node 18447307027957940229 (5) (.node 36893488164598972421 (12) (.node 1208925819614642059608069 (-32) (.node 1208925820177583423094787 (4) (.node 1208944266640186450903045 (-16) (.node 2417851639510741916057603 (-4) (.node 2417870085973344943865861 (12) (.node 340282366920938463481821351518362664963 (-32) (.node 340282366920938463481821632984749441029 (-8) (.node 340282366920939672407640966143242403845 (16) .nil))))))))))))))⟩⟩⟩
noncomputable def pnum201 : List Node := [zflux10, zvel101, zflux20, zvel201, zb, zpos211]
noncomputable def dnum201 : Data := ⟨true,0,0,1,.nil⟩
theorem anum201 : znum201.frame.check (run pnum201 (emit znum201.slot)) dnum201=true := by decide +kernel

noncomputable def zmag201 : Node := ⟨(.mag 2 0 1), ⟨3,-2,⟨true,0,0,1,.nil⟩,⟨true,7,4,64,(.node 281483566645253 (32) (.node 844424930131971 (-1) (.node 18446744086594453511 (-16) (.node 18447025561571164163 (4) (.node 18447307027957940229 (5) (.node 36893488164598972421 (12) (.node 1208925819614642059608069 (-64) (.node 1208925820177583423094787 (4) (.node 1208944266640186450903045 (-16) (.node 2417851639510741916057603 (-4) (.node 2417870085973344943865861 (12) (.node 340282366920938463481821351518362664963 (-32) (.node 340282366920938463481821632984749441029 (-8) (.node 340282366920939672407640966143242403845 (16) .nil))))))))))))))⟩⟩⟩
noncomputable def pmag201 : List Node := [znum201, zmass10, zmag101, zmass20]
noncomputable def dmag201 : Data := ⟨true,0,0,1,.nil⟩
theorem amag201 : zmag201.frame.check (run pmag201 (emit zmag201.slot)) dmag201=true := by decide +kernel

noncomputable def zvel211 : Node := ⟨(.vel 2 1 1), ⟨3,-4,⟨true,6,3,64,(.node 281483566645252 (16) (.node 844424930131970 (-1) (.node 18446744086594453510 (-32) (.node 18447025561571164162 (4) (.node 18447307027957940228 (2) (.node 36893488164598972420 (-8) (.node 1208925820177583423094786 (6) (.node 1208944266358720064126978 (8) (.node 2417851639510741916057602 (-12) (.node 2417870085973344943865860 (-8) (.node 3626777458843900409020418 (8) (.node 340282366920938463481821351518362664962 (-32) (.node 340282366920938463481821632984749441028 (-16) (.node 340282366920939672407640966143242403844 (32) .nil))))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pvel211 : List Node := [zpos211, zk, zpos210, ztau, zpos212]
noncomputable def dvel211 : Data := ⟨true,4,3,32,(.node 562949953421316 (1) (.node 18446744086594453508 (4) (.node 1208925819896108446384132 (-4) (.node 2417851639229266939346948 (4) .nil))))⟩
theorem avel211 : zvel211.frame.check (run pvel211 (emit zvel211.slot)) dvel211=true := by decide +kernel

noncomputable def znum211 : Node := ⟨(.num 2 1 1), ⟨3,-4,⟨true,6,3,64,(.node 17179869186 (32) (.node 281483566645252 (32) (.node 844424930131970 (-5) (.node 18446744086594453510 (-32) (.node 18447025561571164162 (-12) (.node 18447307027957940228 (10) (.node 36893488164598972420 (24) (.node 1208925819614642059608068 (-32) (.node 1208925820177583423094786 (22) (.node 1208944266358720064126978 (8) (.node 1208944266640186450903044 (-32) (.node 2417851639510741916057602 (-28) (.node 2417870085973344943865860 (24) (.node 3626777458843900409020418 (8) (.node 340282366920938463481821351518362664962 (-32) (.node 340282366920938463481821632984749441028 (-16) (.node 340282366920939672407640966143242403844 (32) .nil)))))))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pnum211 : List Node := [zflux10, zvel111, zflux11, zvel101, zflux21, zvel211, zb, zpos221, za, zpos201]
noncomputable def dnum211 : Data := ⟨true,0,0,1,.nil⟩
theorem anum211 : znum211.frame.check (run pnum211 (emit znum211.slot)) dnum211=true := by decide +kernel

noncomputable def zmag211 : Node := ⟨(.mag 2 1 1), ⟨3,-2,⟨true,6,3,64,(.node 281483566645252 (48) (.node 844424930131970 (-5) (.node 18446744086594453510 (-32) (.node 18447025561571164162 (-12) (.node 18447307027957940228 (10) (.node 36893488164598972420 (24) (.node 1208925819614642059608068 (-64) (.node 1208925820177583423094786 (22) (.node 1208944266358720064126978 (8) (.node 1208944266640186450903044 (-32) (.node 2417851639510741916057602 (-28) (.node 2417870085973344943865860 (24) (.node 3626777458843900409020418 (8) (.node 340282366920938463481821351518362664962 (-32) (.node 340282366920938463481821632984749441028 (-16) (.node 340282366920939672407640966143242403844 (32) .nil))))))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pmag211 : List Node := [znum211, zmass10, zmag111, zmass11, zmag101, zmass21]
noncomputable def dmag211 : Data := ⟨true,0,0,1,.nil⟩
theorem amag211 : zmag211.frame.check (run pmag211 (emit zmag211.slot)) dmag211=true := by decide +kernel

noncomputable def zvel202 : Node := ⟨(.vel 2 0 2), ⟨1,-4,⟨true,6,5,128,(.node 844433520066562 (-2) (.node 1125899906842628 (-1) (.node 18447025570161098754 (8) (.node 18447307036547874820 (2) (.node 18447588502934650886 (1) (.node 36893488173188907012 (8) (.node 36893769639575683078 (-4) (.node 1208925820177592013029378 (8) (.node 1208925820459058399805444 (6) (.node 1208944266640195040837636 (-8) (.node 1208944266921661427613702 (-6) (.node 1208962713102798068645894 (-8) (.node 2417851639510750505992194 (-8) (.node 2417851639792216892768260 (-12) (.node 2417870085973353533800452 (8) (.node 2417870086254819920576518 (12) (.node 3626777459125375385731076 (8) (.node 3626795905587978413539334 (-8) (.node 340282366920938463481821351526952599554 (-64) (.node 340282366920938463481821632993339375620 (-16) (.node 340282366920938463500268095596367183878 (32) (.node 340282366920939672407640966151832338436 (32) .nil))))))))))))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pvel202 : List Node := [zpos202, ztau, zpos201]
noncomputable def dvel202 : Data := ⟨true,3,2,16,(.node 18447025548686262275 (1) (.node 340282366920938463481821351505477763075 (-4) .nil))⟩
theorem avel202 : zvel202.frame.check (run pvel202 (emit zvel202.slot)) dvel202=true := by decide +kernel

noncomputable def znum202 : Node := ⟨(.num 2 0 2), ⟨1,-4,⟨true,6,5,128,(.node 281492156579844 (-32) (.node 844433520066562 (-2) (.node 1125899906842628 (-1) (.node 18446744095184388102 (-64) (.node 18447025570161098754 (8) (.node 18447307036547874820 (-6) (.node 18447588502934650886 (1) (.node 36893488173188907012 (-24) (.node 36893769639575683078 (28) (.node 1208925819614650649542660 (64) (.node 1208925820177592013029378 (8) (.node 1208925820459058399805444 (6) (.node 1208944266640195040837636 (24) (.node 1208944266921661427613702 (-6) (.node 1208962713102798068645894 (-8) (.node 2417851639510750505992194 (-8) (.node 2417851639792216892768260 (-12) (.node 2417870085973353533800452 (-24) (.node 2417870086254819920576518 (12) (.node 3626777459125375385731076 (8) (.node 3626795905587978413539334 (-8) (.node 340282366920938463481821351526952599554 (-64) (.node 340282366920938463481821632993339375620 (-16) (.node 340282366920938463500268095596367183878 (-96) (.node 340282366920939672407640966151832338436 (32) .nil)))))))))))))))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pnum202 : List Node := [zflux10, zvel102, zflux20, zvel202, zb, zpos212]
noncomputable def dnum202 : Data := ⟨true,0,0,1,.nil⟩
theorem anum202 : znum202.frame.check (run pnum202 (emit znum202.slot)) dnum202=true := by decide +kernel

noncomputable def zmag202 : Node := ⟨(.mag 2 0 2), ⟨1,-2,⟨true,6,5,128,(.node 281492156579844 (-64) (.node 1125899906842628 (-1) (.node 18447307036547874820 (-6) (.node 18447588502934650886 (1) (.node 36893488173188907012 (-24) (.node 36893769639575683078 (28) (.node 1208925819614650649542660 (128) (.node 1208925820459058399805444 (6) (.node 1208944266640195040837636 (24) (.node 1208944266921661427613702 (-6) (.node 1208962713102798068645894 (-8) (.node 2417851639792216892768260 (-12) (.node 2417870085973353533800452 (-24) (.node 2417870086254819920576518 (12) (.node 3626777459125375385731076 (8) (.node 3626795905587978413539334 (-8) (.node 340282366920938463481821632993339375620 (-16) (.node 340282366920938463500268095596367183878 (-96) (.node 340282366920939672407640966151832338436 (32) .nil)))))))))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pmag202 : List Node := [znum202, zmass10, zmag102, zmass20]
noncomputable def dmag202 : Data := ⟨true,0,0,1,.nil⟩
theorem amag202 : zmag202.frame.check (run pmag202 (emit zmag202.slot)) dmag202=true := by decide +kernel

noncomputable def znum212 : Node := ⟨(.num 2 1 2), ⟨1,-4,⟨true,0,0,1,.nil⟩,⟨true,5,4,64,(.node 17179869189 (32) (.node 844424930131973 (-1) (.node 18447025561571164165 (-28) (.node 1208925820177583423094789 (6) (.node 1208944266358720064126981 (8) (.node 2417851639510741916057605 (-12) (.node 3626777458843900409020421 (8) (.node 340282366920938463481821351518362664965 (96) .nil))))))))⟩⟩⟩
noncomputable def pnum212 : List Node := [zflux10, zvel112, zflux11, zvel102, zflux21, zvel212, zb, zpos222, za, zpos202]
noncomputable def dnum212 : Data := ⟨true,0,0,1,.nil⟩
theorem anum212 : znum212.frame.check (run pnum212 (emit znum212.slot)) dnum212=true := by decide +kernel

noncomputable def zmag212 : Node := ⟨(.mag 2 1 2), ⟨1,-2,⟨true,0,0,1,.nil⟩,⟨true,5,4,64,(.node 844424930131973 (-1) (.node 18447025561571164165 (-28) (.node 1208925820177583423094789 (6) (.node 1208944266358720064126981 (8) (.node 2417851639510741916057605 (-12) (.node 3626777458843900409020421 (8) (.node 340282366920938463481821351518362664965 (96) .nil)))))))⟩⟩⟩
noncomputable def pmag212 : List Node := [znum212, zmass10, zmag112, zmass11, zmag102, zmass21]
noncomputable def dmag212 : Data := ⟨true,0,0,1,.nil⟩
theorem amag212 : zmag212.frame.check (run pmag212 (emit zmag212.slot)) dmag212=true := by decide +kernel

noncomputable def zpos300 : Node := ⟨(.pos 3 0 0), ⟨2,-3,⟨true,1,0,3,(.node 115792089237316195423570985008687907853269984665640564039457584007913129639936 (1) .nil)⟩,⟨true,8,6,384,(.node 844433520066564 (4) (.node 1125899906842630 (-1) (.node 18446744095184388104 (96) (.node 18447025570161098756 (-16) (.node 18447307036547874822 (4) (.node 18447588502934650888 (1) (.node 36893769639575683080 (-36) (.node 1208925820177592013029380 (-16) (.node 1208925820459058399805446 (6) (.node 1208944266640195040837638 (-8) (.node 1208944266921661427613704 (-6) (.node 1208962713102798068645896 (-8) (.node 2417851639510750505992196 (16) (.node 2417851639792216892768262 (-12) (.node 2417870086254819920576520 (12) (.node 3626777459125375385731078 (8) (.node 3626795905587978413539336 (-8) (.node 340282366920938463481821351526952599556 (128) (.node 340282366920938463481821632993339375622 (-32) (.node 340282366920938463500268095596367183880 (160) (.node 340282366920939672407640966151832338438 (64) .nil)))))))))))))))))))))⟩⟩⟩
noncomputable def ppos300 : List Node := [zradial30, znum100, zpos200, znum101, zpos201, znum102, zpos202, znum200, zpos100, znum201, zpos101, znum202, zpos102]
noncomputable def dpos300 : Data := ⟨true,0,0,1,.nil⟩
theorem apos300 : zpos300.frame.check (run ppos300 (emit zpos300.slot)) dpos300=true := by decide +kernel

noncomputable def zpos310 : Node := ⟨(.pos 3 1 0), ⟨2,-3,⟨true,7,5,384,(.node 281492156579845 (-96) (.node 844433520066563 (14) (.node 1125899906842629 (-3) (.node 18446744095184388103 (192) (.node 18447025570161098755 (-56) (.node 18447307036547874821 (62) (.node 18447588502934650887 (3) (.node 36893488173188907013 (-8) (.node 36893769639575683079 (-108) (.node 1208925820177592013029379 (-56) (.node 1208925820459058399805445 (18) (.node 1208944266640195040837637 (8) (.node 1208944266921661427613703 (-18) (.node 1208962713102798068645895 (-24) (.node 2417851639510750505992195 (56) (.node 2417851639792216892768261 (-36) (.node 2417870085973353533800453 (-8) (.node 2417870086254819920576519 (36) (.node 3626777459125375385731077 (24) (.node 3626795905587978413539335 (-24) (.node 340282366920938463481821351526952599555 (448) (.node 340282366920938463481821632993339375621 (-304) (.node 340282366920938463500268095596367183879 (480) (.node 340282366920939672407640966151832338437 (96) (.node 497323236409786642155382248146820840100456150797347717440463976893159497012554850369541 (128) .nil)))))))))))))))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def ppos310 : List Node := [zradial31, znum100, zpos210, znum101, zpos211, znum102, zpos212, znum110, zpos200, znum111, zpos201, znum112, zpos202, znum200, zpos110, znum201, zpos111, znum202, zpos112, znum210, zpos100, znum211, zpos101, znum212, zpos102]
noncomputable def dpos310 : Data := ⟨true,7,5,192,(.node 17179869191 (-32) (.node 844424930131975 (-1) (.node 18447025561571164167 (28) (.node 1208925820177583423094791 (6) (.node 1208944266358720064126983 (8) (.node 2417851639510741916057607 (-12) (.node 3626777458843900409020423 (8) (.node 340282366920938463481821351518362664967 (-128) .nil))))))))⟩
theorem apos310 : zpos310.frame.check (run ppos310 (emit zpos310.slot)) dpos310=true := by decide +kernel

noncomputable def zpos301 : Node := ⟨(.pos 3 0 1), ⟨3,-4,⟨true,9,6,1536,(.node 25769803781 (-768) (.node 844433520066565 (48) (.node 1407374883553283 (-1) (.node 18447025570161098757 (96) (.node 18447307036547874823 (-144) (.node 18447588511524585475 (48) (.node 18447869977911361541 (17) (.node 36893488173188907015 (576) (.node 36893769639575683081 (96) (.node 36893769648165617667 (-176) (.node 36894051114552393733 (40) (.node 36894332580939169799 (-16) (.node 55340232251193425925 (80) (.node 55340513717580201991 (-192) (.node 1208925820177592013029381 (-192) (.node 1208944266358728654061573 (-576) (.node 1208944266640195040837639 (384) (.node 1208944266921670017548291 (-160) (.node 1208944267203136404324357 (-72) (.node 1208962713102798068645897 (-192) (.node 1208962713665739432132615 (72) (.node 1208981159846876073164807 (32) (.node 2417851639510750505992197 (192) (.node 2417851640073691869478915 (24) (.node 2417870085973353533800455 (-192) (.node 2417870086254828510511107 (128) (.node 2417870086536294897287173 (72) (.node 2417888532717431538319365 (32) (.node 2417888532998897925095431 (-96) (.node 3626777459406850362441731 (-64) (.node 3626795905869453390249989 (32) (.node 3626814352332056418058247 (32) (.node 4835703278740008855404547 (48) (.node 4835721725202611883212805 (-48) (.node 340282366920938463481821351526952599557 (-1536) (.node 340282366920938463481821914468316086275 (-32) (.node 340282366920938463481822195934702862341 (-48) (.node 340282366920938463500268095604957118467 (1408) (.node 340282366920938463500268658537730670599 (48) (.node 340282366920938463518714839674371702791 (704) (.node 340282366920939672407641247626809049091 (-128) (.node 340282366920939672407641529093195825157 (192) (.node 340282366920939672426087710229836857349 (-384) (.node 340282366920939672426087991696223633415 (-192) (.node 340282366920940881333460580785302011907 (384) (.node 340282366920940881333460862251688787973 (-192) (.node 340282366920940881351907324854716596231 (192) (.node 1461501637330902918203684832716283019681702346757 (-1536) (.node 7588550360256754183279148073529370729071901715047420004889892225542594889852649477 (768) (.node 497323236409786642155382248146820840100456150797347717440463976893177943756632854888453 (256) (.node 32592575621351777380295131014550050576823494298654980010178247189670100796213387324704161797 (-768) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def ppos301 : List Node := [zik, zflux10, zvel200, zflux20, zvel100, zflux30, zpos300, zb, zpos310, znum100, znum101, zvel201, znum102, zvel202, znum200, znum201, zvel101, znum202, zvel102, zlongitudinal30]
noncomputable def dpos301 : Data := ⟨true,9,6,768,(.node 562958543355911 (24) (.node 844433520066563 (-8) (.node 1125899906842629 (-3) (.node 18446744095184388103 (192) (.node 18447025561571164169 (-48) (.node 18447025570161098755 (32) (.node 18447307036547874821 (12) (.node 18447588502934650887 (11) (.node 36893769639575683079 (-60) (.node 1208925819896117036318727 (-96) (.node 1208925820177592013029379 (32) (.node 1208925820459058399805445 (18) (.node 1208944266358720064126985 (96) (.node 1208944266640195040837637 (-24) (.node 1208944266921661427613703 (-54) (.node 1208962713102798068645895 (-40) (.node 2417851639229275529281543 (96) (.node 2417851639510750505992195 (-32) (.node 2417851639792216892768261 (-36) (.node 2417870086254819920576519 (84) (.node 3626777459125375385731077 (24) (.node 3626795905587978413539335 (-40) (.node 340282366920938463481821351526952599555 (-256) (.node 340282366920938463481821632993339375621 (-96) (.node 340282366920938463481821914459726151687 (-24) (.node 340282366920938463500268095596367183879 (320) (.node 340282366920939672407640966151832338437 (192) (.node 340282366920939672407641247618219114503 (96) (.node 340282366920940881333460580776712077319 (-96) .nil)))))))))))))))))))))))))))))⟩
theorem apos301 : zpos301.frame.check (run ppos301 (emit zpos301.slot)) dpos301=true := by decide +kernel

noncomputable def zvel220 : Node := ⟨(.vel 2 2 0), ⟨2,-3,⟨true,4,2,32,(.node 281483566645250 (8) (.node 562949953421316 (-1) (.node 18446744086594453508 (-12) (.node 1208925819896108446384132 (4) (.node 2417851639229266939346948 (-4) (.node 340282366920938463463374607440358146050 (-16) .nil))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pvel220 : List Node := [zpos220, zk, zpos221]
noncomputable def dvel220 : Data := ⟨true,2,0,4,(.node 2 (1) .nil)⟩
theorem avel220 : zvel220.frame.check (run pvel220 (emit zvel220.slot)) dvel220=true := by decide +kernel

noncomputable def znum220 : Node := ⟨(.num 2 2 0), ⟨2,-3,⟨true,4,2,32,(.node 562949953421316 (-1) (.node 18446744086594453508 (4) (.node 1208925819896108446384132 (4) (.node 2417851639229266939346948 (-4) (.node 340282366920938463463374607440358146050 (16) (.node 26959946667150639794667015087019630673637144422540572481112200183810 (32) .nil))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pnum220 : List Node := [zflux10, zflux11, zvel110, zvel100, zflux22, zvel220, zb, za, zpos210]
noncomputable def dnum220 : Data := ⟨true,0,0,1,.nil⟩
theorem anum220 : znum220.frame.check (run pnum220 (emit znum220.slot)) dnum220=true := by decide +kernel

noncomputable def zmag220 : Node := ⟨(.mag 2 2 0), ⟨2,-3,⟨true,4,2,32,(.node 562949953421316 (-1) (.node 18446744086594453508 (4) (.node 1208925819896108446384132 (4) (.node 2417851639229266939346948 (-4) (.node 340282366920938463463374607440358146050 (16) (.node 26959946667150639794667015087019630673637144422540572481112200183810 (32) (.node 1766847064778384329583297500742918515827483896875618958121606209882554370 (-32) .nil)))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def pmag220 : List Node := [znum220, zmass10, zmass11, zmag110, zmag100, zmass22]
noncomputable def dmag220 : Data := ⟨true,0,0,1,.nil⟩
theorem amag220 : zmag220.frame.check (run pmag220 (emit zmag220.slot)) dmag220=true := by decide +kernel

noncomputable def zpos320 : Node := ⟨(.pos 3 2 0), ⟨2,-3,⟨true,1,0,3,(.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444736 (1) .nil)⟩,⟨true,6,4,128,(.node 17179869190 (-32) (.node 844424930131974 (-1) (.node 18447025561571164166 (36) (.node 1208925820177583423094790 (6) (.node 1208944266358720064126982 (8) (.node 2417851639510741916057606 (-12) (.node 3626777458843900409020422 (8) (.node 340282366920938463481821351518362664966 (-160) .nil))))))))⟩⟩⟩
noncomputable def ppos320 : List Node := [zradial32, znum100, zpos220, znum101, zpos221, znum102, zpos222, znum110, zpos210, znum111, zpos211, znum112, zpos212, zpos200, zpos201, zpos202, znum200, znum201, znum202, znum210, zpos110, znum211, zpos111, znum212, zpos112, znum220, zpos100, znum221, zpos101, znum222, zpos102]
noncomputable def dpos320 : Data := ⟨true,0,0,1,.nil⟩
theorem apos320 : zpos320.frame.check (run ppos320 (emit zpos320.slot)) dpos320=true := by decide +kernel

noncomputable def zpos311 : Node := ⟨(.pos 3 1 1), ⟨3,-4,⟨true,2,1,6,(.node 6277101735386680763835789423207666416102355444468329480192 (-6) (.node 115792089237316195423570985008687907853269984665640564039457584007921719574528 (-3) (.node 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022966381903872 (3) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059104751587407479963648 (2) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440507041185792 (-3) .nil)))))⟩,⟨true,8,5,384,(.node 562958543355910 (48) (.node 844433520066562 (-20) (.node 1125899906842628 (-3) (.node 18446744095184388102 (-336) (.node 18447025561571164168 (-72) (.node 18447025570161098754 (80) (.node 18447307036547874820 (12) (.node 18447588502934650886 (12) (.node 36893769639575683078 (144) (.node 1208925819896117036318726 (-144) (.node 1208925820177592013029378 (80) (.node 1208925820459058399805444 (18) (.node 1208944266358720064126984 (144) (.node 1208944266640195040837636 (-24) (.node 1208944266921661427613702 (-54) (.node 1208962713102798068645894 (-24) (.node 2417851639229275529281542 (96) (.node 2417851639510750505992194 (-80) (.node 2417851639792216892768260 (-36) (.node 2417870086254819920576518 (72) (.node 3626777459125375385731076 (24) (.node 3626795905587978413539334 (-24) (.node 340282366920938463481821351526952599554 (-640) (.node 340282366920938463481821632993339375620 (-96) (.node 340282366920938463481821914459726151686 (-36) (.node 340282366920938463500268095596367183878 (-528) (.node 340282366920939672407640966151832338436 (192) (.node 340282366920939672407641247618219114502 (144) (.node 340282366920940881333460580776712077318 (-144) .nil)))))))))))))))))))))))))))))⟩⟩⟩
noncomputable def ppos311 : List Node := [zik, zflux10, zvel210, zflux11, zvel200, zflux20, zvel110, zflux21, zvel100, zflux31, zpos310, zb, zpos320, za, zpos300, znum100, znum101, zvel211, znum102, zvel212, znum110, znum111, zvel201, znum112, zvel202, znum200, znum201, zvel111, znum202, zvel112, znum210, znum211, zvel101, znum212, zvel102, zlongitudinal31]
noncomputable def dpos311 : Data := ⟨true,0,0,1,.nil⟩
theorem apos311 : zpos311.frame.check (run ppos311 (emit zpos311.slot)) dpos311=true := by decide +kernel

noncomputable def zarea100 : Node := ⟨(.area 1 0 0), ⟨-3,-3,⟨true,0,0,1,.nil⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def parea100 : List Node := [zpos101, zpos212, zpos102, zpos211, zpos201, zpos112, zpos202, zpos111]
noncomputable def darea100 : Data := ⟨true,6,4,16,(.node 562949953421318 (-1) (.node 18446744086594453510 (-4) (.node 1208925819896108446384134 (4) (.node 2417851639229266939346950 (-4) .nil))))⟩
theorem aarea100 : zarea100.frame.check (run parea100 (emit zarea100.slot)) darea100=true := by decide +kernel

noncomputable def zarea101 : Node := ⟨(.area 1 0 1), ⟨1,-4,⟨true,0,0,1,.nil⟩,⟨true,3,2,4,(.node 281474976710659 (1) .nil)⟩⟩⟩
noncomputable def parea101 : List Node := [zpos102, zpos210, zpos100, zpos212, zpos202, zpos110, zpos200, zpos112]
noncomputable def darea101 : Data := ⟨true,0,0,1,.nil⟩
theorem aarea101 : zarea101.frame.check (run parea101 (emit zarea101.slot)) darea101=true := by decide +kernel

noncomputable def zarea102 : Node := ⟨(.area 1 0 2), ⟨1,-4,⟨true,2,1,4,(.node 281474976710656 (-1) (.node 18446744078004518914 (2) .nil))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def parea102 : List Node := [zpos100, zpos211, zpos101, zpos210, zpos200, zpos111, zpos201, zpos110]
noncomputable def darea102 : Data := ⟨true,0,0,1,.nil⟩
theorem aarea102 : zarea102.frame.check (run parea102 (emit zarea102.slot)) darea102=true := by decide +kernel

noncomputable def zpos312 : Node := ⟨(.pos 3 1 2), ⟨3,-2,⟨true,9,6,1536,(.node 25769803783 (2304) (.node 562967133290501 (-192) (.node 1407374883553285 (-3) (.node 18446744103774322693 (1344) (.node 18447025570161098759 (-1152) (.node 18447588511524585477 (-64) (.node 18447869977911361543 (3) (.node 36893488173188907017 (-576) (.node 36893769648165617669 (-464) (.node 36894051114552393735 (456) (.node 55340232251193425927 (-336) (.node 1208925819896125626253317 (576) (.node 1208925820740533376516101 (24) (.node 1208944266358728654061575 (768) (.node 1208944266921670017548293 (280) (.node 1208944267203136404324359 (-24) (.node 1208962713102806658580485 (96) (.node 1208962713384273045356551 (192) (.node 2417851639229284119216133 (-384) (.node 2417851640073691869478917 (-72) (.node 2417870086254828510511109 (-352) (.node 2417870086536294897287175 (72) (.node 2417888532717431538319367 (-288) (.node 3626777459406850362441733 (96) (.node 3626795905587987003473925 (96) (.node 3626795905869453390249991 (-96) (.node 4835703278740008855404549 (-48) (.node 4835721725202611883212807 (48) (.node 340282366920938463481821351526952599559 (5376) (.node 340282366920938463481821914468316086277 (48) (.node 340282366920938463500268095604957118469 (1216) (.node 340282366920938463500268377071343894535 (-2496) (.node 340282366920939672407641247626809049093 (-192) (.node 340282366920939672426087710229836857351 (384) (.node 340282366920940881333460580785302011909 (192) (.node 680564733841876926963642703028135395335 (1536) (.node 1461501637330902918203684832716283019681702346759 (4608) (.node 95780971304118053647396689196894323976171220906278919 (1536) (.node 7588550360256754183279148073529370729071901715047420004889892225542594889852649479 (-2304) (.node 497323236409786642155382248146820840100456150797347717440463976893177943756632854888455 (-768) (.node 32592575621351777380295131014550050576823494298654980010178247189670100796213387324704161799 (2304) .nil)))))))))))))))))))))))))))))))))))))))))⟩,⟨true,2,1,6,(.node 6277101735386680763835789423207666416102355444464034512898 (-6) (.node 115792089237316195423570985008687907853269984665640564039457584007917424607234 (-3) (.node 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936578 (3) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059104751587403184996354 (2) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218498 (-3) .nil)))))⟩⟩⟩
noncomputable def ppos312 : List Node := [zk, zmass20, zvel100, zarea100, zvel101, zarea101, zvel102, zarea102, zvel200, zpos201, zpos212, zpos202, zpos211, zpos301, zkS, zpos311]
noncomputable def dpos312 : Data := ⟨true,11,6,384,(.node 562958543355913 (24) (.node 844433520066565 (-20) (.node 1125899906842631 (-3) (.node 18446744095184388105 (-336) (.node 18447025561571164171 (-72) (.node 18447025570161098757 (80) (.node 18447307036547874823 (12) (.node 18447588502934650889 (18) (.node 36893769639575683081 (168) (.node 1208925819896117036318729 (-96) (.node 1208925820177592013029381 (80) (.node 1208925820459058399805447 (18) (.node 1208944266358720064126987 (144) (.node 1208944266640195040837639 (-24) (.node 1208944266921661427613705 (-78) (.node 1208962713102798068645897 (-24) (.node 2417851639229275529281545 (96) (.node 2417851639510750505992197 (-80) (.node 2417851639792216892768263 (-36) (.node 2417870086254819920576521 (96) (.node 3626777459125375385731079 (24) (.node 3626795905587978413539337 (-24) (.node 340282366920938463481821351526952599557 (-640) (.node 340282366920938463481821632993339375623 (-96) (.node 340282366920938463481821914459726151689 (-60) (.node 340282366920938463500268095596367183881 (-624) (.node 340282366920939672407640966151832338439 (192) (.node 340282366920939672407641247618219114505 (240) (.node 340282366920940881333460580776712077321 (-240) .nil)))))))))))))))))))))))))))))⟩
theorem apos312 : zpos312.frame.check (run ppos312 (emit zpos312.slot)) dpos312=true := by decide +kernel

noncomputable def zpos330 : Node := ⟨(.pos 3 3 0), ⟨2,-3,⟨true,5,3,384,(.node 562958543355907 (-14) (.node 844424930131973 (-1) (.node 18446744095184388099 (-8) (.node 18447025561571164165 (36) (.node 1208925820177583423094789 (6) (.node 1208944266358720064126981 (8) (.node 2417851639229275529281539 (-8) (.node 2417851639510741916057605 (-12) (.node 3626777458843900409020421 (8) (.node 340282366920938463463374888915334856707 (48) (.node 340282366920938463481821351518362664965 (-160) (.node 340282366920939672389194222073827819523 (32) (.node 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806640875208707 (128) .nil)))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def ppos330 : List Node := [zradial33, znum100, znum101, znum102, znum110, zpos220, znum111, zpos221, znum112, zpos222, zpos210, zpos211, zpos212, zpos200, zpos201, zpos202, znum200, znum201, znum202, znum210, znum211, znum212, znum220, zpos110, znum221, zpos111, znum222, zpos112, zpos100, zpos101, zpos102]
noncomputable def dpos330 : Data := ⟨true,3,1,24,(.node 281474976710659 (-1) (.node 340282366920938463463374607431768211459 (4) .nil))⟩
theorem apos330 : zpos330.frame.check (run ppos330 (emit zpos330.slot)) dpos330=true := by decide +kernel

noncomputable def zpos321 : Node := ⟨(.pos 3 2 1), ⟨3,-4,⟨true,7,4,1536,(.node 281492156579843 (672) (.node 562958543355909 (240) (.node 844433520066561 (-80) (.node 1125899906842627 (-27) (.node 18446744095184388101 (-960) (.node 18447025561571164167 (-288) (.node 18447025570161098753 (320) (.node 18447307036547874819 (-296) (.node 18447588502934650885 (48) (.node 36893488173188907011 (80) (.node 36893769639575683077 (576) (.node 1208925819614650649542659 (-192) (.node 1208925819896117036318725 (-576) (.node 1208925820177592013029377 (320) (.node 1208925820459058399805443 (144) (.node 1208944266358720064126983 (576) (.node 1208944266640195040837635 (-32) (.node 1208944266921661427613701 (-216) (.node 1208962713102798068645893 (-96) (.node 2417851639229275529281541 (192) (.node 2417851639510750505992193 (-320) (.node 2417851639792216892768259 (-264) (.node 2417870085973353533800451 (32) (.node 2417870086254819920576517 (288) (.node 3626777459125375385731075 (192) (.node 3626795905587978413539333 (-96) (.node 4835703278458533878693891 (-48) (.node 340282366920938463463374607448948080643 (-1536) (.node 340282366920938463463375451856698343427 (48) (.node 340282366920938463481821351526952599553 (-2560) (.node 340282366920938463481821632993339375619 (1024) (.node 340282366920938463481821914459726151685 (-144) (.node 340282366920938463500268095596367183877 (-2112) (.node 340282366920939672389194785015191306243 (-192) (.node 340282366920939672407640966151832338435 (384) (.node 340282366920939672407641247618219114501 (576) (.node 340282366920940881315014118173684269059 (192) (.node 340282366920940881333460580776712077317 (-576) (.node 26959946667150639794667015087019630673637144422540572481120790118403 (-1536) (.node 497323236409786642155382248146820840100456150797347717440463976893159497012554850369539 (-512) (.node 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787993355223043 (768) (.node 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884934087550718879727619 (768) (.node 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171989927362563 (-768) .nil)))))))))))))))))))))))))))))))))))))))))))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def ppos321 : List Node := [zik, zflux10, zvel220, zflux11, zvel210, zvel200, zflux20, zflux21, zvel110, zflux22, zvel100, zflux32, zpos320, zb, zpos330, za, zpos310, znum100, znum101, zvel221, znum102, zvel222, znum110, znum111, zvel211, znum112, zvel212, zvel201, zvel202, znum200, znum201, znum202, znum210, znum211, zvel111, znum212, zvel112, znum220, znum221, zvel101, znum222, zvel102, zlongitudinal32]
noncomputable def dpos321 : Data := ⟨true,7,4,256,(.node 17179869189 (-32) (.node 281483566645255 (16) (.node 844424930131973 (-5) (.node 18447025561571164165 (36) (.node 1208925819614642059608071 (-32) (.node 1208925820177583423094789 (26) (.node 1208944266358720064126981 (24) (.node 2417851639510741916057605 (-44) (.node 3626777458843900409020421 (24) (.node 340282366920938463463375170381721632773 (8) (.node 340282366920938463481821351518362664965 (-192) (.node 340282366920939672389194503540214595589 (-32) (.node 340282366920940881315013836698707558405 (32) .nil)))))))))))))⟩
theorem apos321 : zpos321.frame.check (run ppos321 (emit zpos321.slot)) dpos321=true := by decide +kernel

noncomputable def zarea110 : Node := ⟨(.area 1 1 0), ⟨-3,-3,⟨true,0,0,1,.nil⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def parea110 : List Node := [zpos101, zpos222, zpos102, zpos221, zpos212, zpos211, zpos201, zpos202, zpos112, zpos111]
noncomputable def darea110 : Data := ⟨true,0,0,1,.nil⟩
theorem aarea110 : zarea110.frame.check (run parea110 (emit zarea110.slot)) darea110=true := by decide +kernel

noncomputable def zarea111 : Node := ⟨(.area 1 1 1), ⟨1,-4,⟨true,2,1,4,(.node 8589934592 (-2) (.node 281474976710658 (1) .nil))⟩,⟨true,0,0,1,.nil⟩⟩⟩
noncomputable def parea111 : List Node := [zpos102, zpos220, zpos100, zpos222, zpos210, zpos212, zpos202, zpos200, zpos110, zpos112]
noncomputable def darea111 : Data := ⟨true,4,1,2,(.node 4 (1) .nil)⟩
theorem aarea111 : zarea111.frame.check (run parea111 (emit zarea111.slot)) darea111=true := by decide +kernel

noncomputable def zarea112 : Node := ⟨(.area 1 1 2), ⟨1,-4,⟨true,0,0,1,.nil⟩,⟨true,1,0,2,(.node 1 (-1) .nil)⟩⟩⟩
noncomputable def parea112 : List Node := [zpos100, zpos221, zpos101, zpos220, zpos211, zpos210, zpos200, zpos201, zpos111, zpos110]
noncomputable def darea112 : Data := ⟨true,0,0,1,.nil⟩
theorem aarea112 : zarea112.frame.check (run parea112 (emit zarea112.slot)) darea112=true := by decide +kernel

noncomputable def zpos322 : Node := ⟨(.pos 3 2 2), ⟨3,-2,⟨true,1,0,6,(.node 6277101735386680763835789423207666416102355444464034512897 (6) (.node 411376139330301510538742295639337626245683966408394965837152257 (3) (.node 115792089237316195423570985008687907853269984665640564039457584007917424607233 (3) (.node 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936577 (-3) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059104751587403184996353 (-2) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218497 (3) .nil))))))⟩,⟨true,8,5,1536,(.node 281492156579846 (672) (.node 1125899906842630 (-3) (.node 18446744095184388104 (576) (.node 18447307036547874822 (-392) (.node 36893488173188907014 (80) (.node 1208925819614650649542662 (-192) (.node 1208925820459058399805446 (24) (.node 1208944266640195040837638 (64) (.node 2417851639792216892768262 (-72) (.node 2417870085973353533800454 (32) (.node 3626777459125375385731078 (96) (.node 4835703278458533878693894 (-48) (.node 340282366920938463463374607448948080646 (-1536) (.node 340282366920938463481821632993339375622 (1984) (.node 340282366920939672407640966151832338438 (-384) (.node 680564733841876926945195958950130876422 (-1536) (.node 26959946667150639794667015087019630673637144422540572481120790118406 (-1536) (.node 497323236409786642155382248146820840100456150797347717440463976893159497012554850369542 (-512) (.node 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787993355223046 (768) (.node 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884934087550718879727622 (768) (.node 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171989927362566 (-768) .nil)))))))))))))))))))))⟩⟩⟩
noncomputable def ppos322 : List Node := [zk, zmass21, zvel100, zarea110, zvel101, zarea111, zvel102, zarea112, zvel110, zarea100, zvel111, zarea101, zvel112, zarea102, zvel210, zpos201, zpos222, zpos202, zpos221, zpos211, zpos212, zpos311, zkS, zpos321]
noncomputable def dpos322 : Data := ⟨true,0,0,1,.nil⟩
theorem apos322 : zpos322.frame.check (run ppos322 (emit zpos322.slot)) dpos322=true := by decide +kernel

noncomputable def zvel321 : Node := ⟨(.vel 3 2 1), ⟨3,-2,⟨true,3,1,24,(.node 6277101735386680763835789423207666416102355444472624447488 (12) (.node 6277101735386680763835789423207666416102355725939011223554 (6) (.node 6277101735386680763835789423207667625028175059097504186370 (-12) (.node 411376139330301510538742295639337626245683966408394974427086848 (6) (.node 411376139330301510538742295639337626245683966408676440813862914 (3) (.node 411376139330301510538742295639337626246892892228009599306825730 (-6) (.node 115792089237316195423570985008687907853269984665640564039457584007926014541824 (6) (.node 115792089237316195423570985008687907853269984665640564039457584289392401317890 (3) (.node 115792089237316195423570985008687907853269984665640565248383403622550894280706 (-6) (.node 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022970676871168 (-6) (.node 2135987035920910082395021706169552114602704522356652769947041607822219725780640550304437063647234 (-3) (.node 2135987035920910082395021706169552114602704522356652769947041607822219726989566369637595556610050 (6) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843333770412034 (8) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059104751587411774930944 (-4) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059104751868878161707010 (-2) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948761268030571202036654669826 (4) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440511336153088 (6) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212721977722929154 (3) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939233489000032055136215891970 (-6) .nil)))))))))))))))))))⟩,⟨true,9,6,6144,(.node 25769803785 (-1536) (.node 562967133290503 (1152) (.node 844433520066569 (-48) (.node 1125908496777221 (48) (.node 1407374883553287 (-3) (.node 18446744103774322695 (-768) (.node 18447025570161098761 (576) (.node 18447307045137809413 (-192) (.node 18447588511524585479 (-296) (.node 36893769648165617671 (1232) (.node 1208925819896125626253319 (-2688) (.node 1208925820177592013029385 (288) (.node 1208925820459066989740037 (-240) (.node 1208925820740533376516103 (30) (.node 1208944266358728654061577 (2688) (.node 1208944266640203630772229 (192) (.node 1208944266921670017548295 (416) (.node 1208962713102806658580487 (-352) (.node 2417851639229284119216135 (768) (.node 2417851639510750505992201 (-576) (.node 2417851639792225482702853 (384) (.node 2417851640073691869478919 (-120) (.node 2417870086254828510511111 (480) (.node 3626777458843908998955017 (384) (.node 3626777459125383975665669 (-192) (.node 3626777459406850362441735 (240) (.node 3626795905587987003473927 (-256) (.node 4835703278740008855404551 (-240) (.node 6044629098073167348367367 (96) (.node 340282366920938463463374888923924791303 (-1536) (.node 340282366920938463463375451865288278021 (-96) (.node 340282366920938463481821351526952599561 (-7680) (.node 340282366920938463481821633001929310213 (1920) (.node 340282366920938463481821914468316086279 (1696) (.node 340282366920938463500268095604957118471 (-4224) (.node 340282366920939672389194222082417754119 (3072) (.node 340282366920939672389194785023781240837 (384) (.node 340282366920939672407640966160422273029 (-1536) (.node 340282366920939672407641247626809049095 (-3200) (.node 340282366920940881315014118182274203653 (-384) (.node 340282366920940881333460580785302011911 (-384) (.node 680564733841876926945195958958720811013 (-3072) (.node 680564733841876926945196240425107587079 (-1536) (.node 680564733841878135871015573583600549895 (3072) (.node 26959946667150639794667015087019630673637144422540572762595766829063 (-1536) (.node 26959946667150639794667015087019630673637145631466392095754259791879 (3072) (.node 497323236409786642155382248146820840100456150797347717440463976893159497294029827080199 (-512) (.node 497323236409786642155382248146820840100456150797347717440463978102085316627188320043015 (1024) (.node 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586501069468331933703 (768) (.node 601226901190101306339707032778070279008174732520529886901066488712245510429339761526708152512320402626824896519 (-1536) (.node 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884934087832193856438279 (768) (.node 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266256093859907165352349401095 (-1536) (.node 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903453464904073223 (-768) (.node 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280139040361722786623397036039 (1536) .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))⟩⟩⟩
noncomputable def pvel321 : List Node := [zpos321, zk, zpos320, ztau, zpos322]
noncomputable def dvel321 : Data := ⟨true,0,0,1,.nil⟩
theorem avel321 : zvel321.frame.check (run pvel321 (emit zvel321.slot)) dvel321=true := by decide +kernel

noncomputable def zpos331 : Node := ⟨(.pos 3 3 1), ⟨3,-4,⟨true,2,1,6,(.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843338065379328 (-1) (.node 169230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983350278405984020856832 (3) (.node 11090678776483259438313656736572334813745748301503266300681918322458485231222502492159897624416558312389564843845614287320191598592 (-3) .nil)))⟩,⟨true,6,3,192,(.node 17179869188 (24) (.node 281483566645254 (12) (.node 844424930131972 (-2) (.node 18447025561571164164 (-24) (.node 1208925819614642059608070 (-24) (.node 1208925820177583423094788 (9) (.node 1208944266358720064126980 (4) (.node 2417851639510741916057604 (-12) (.node 3626777458843900409020420 (4) (.node 340282366920938463463375170381721632772 (6) (.node 340282366920938463481821351518362664964 (88) (.node 340282366920939672389194503540214595588 (-24) (.node 340282366920940881315013836698707558404 (24) .nil)))))))))))))⟩⟩⟩
noncomputable def ppos331 : List Node := [zik, zflux10, zflux11, zvel220, zvel210, zvel200, zflux20, zflux21, zflux22, zvel110, zvel100, zflux33, zpos330, zb, za, zpos320, znum100, znum101, znum102, znum110, znum111, zvel221, znum112, zvel222, zvel211, zvel212, zvel201, zvel202, znum200, znum201, znum202, znum210, znum211, znum212, znum220, znum221, zvel111, znum222, zvel112, zvel101, zvel102, zlongitudinal33]
noncomputable def dpos331 : Data := ⟨true,0,0,1,.nil⟩
theorem apos331 : zpos331.frame.check (run ppos331 (emit zpos331.slot)) dpos331=true := by decide +kernel

noncomputable def znum321 : Node := ⟨(.num 3 2 1), ⟨3,-2,⟨true,3,1,24,(.node 6277101735386680763835789423207666416102355444472624447488 (72) (.node 6277101735386680763835789423207666416102355725939011223554 (12) (.node 6277101735386680763835789423207667625028175059097504186370 (-24) (.node 411376139330301510538742295639337626245683966408394974427086848 (6) (.node 411376139330301510538742295639337626245683966408676440813862914 (3) (.node 411376139330301510538742295639337626246892892228009599306825730 (-6) (.node 115792089237316195423570985008687907853269984665640564039457584007926014541824 (30) (.node 115792089237316195423570985008687907853269984665640564039457584289392401317890 (3) (.node 115792089237316195423570985008687907853269984665640565248383403622550894280706 (-6) (.node 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022970676871168 (-30) (.node 2135987035920910082395021706169552114602704522356652769947041607822219725780640550304437063647234 (-3) (.node 2135987035920910082395021706169552114602704522356652769947041607822219726989566369637595556610050 (6) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843333770412034 (8) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059104751587411774930944 (-32) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059104751868878161707010 (-2) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948761268030571202036654669826 (4) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440511336153088 (30) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212721977722929154 (3) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939233489000032055136215891970 (-6) (.node 169230328010303641331690318856389386196071598838855992136870091590247882556495704531248437872567112920983368725150057730408448 (36) (.node 11090678776483259438313656736572334813745748301503266300681918322458485231222502492159897624416558312389564843864061031393901150208 (-36) .nil)))))))))))))))))))))⟩,⟨true,9,6,6144,(.node 562967133290503 (-480) (.node 844433520066569 (-48) (.node 1125908496777221 (144) (.node 1407374883553287 (-3) (.node 18446744103774322695 (12672) (.node 18447025570161098761 (4032) (.node 18447307045137809413 (-576) (.node 18447588511524585479 (-872) (.node 36893769648165617671 (-5680) (.node 1208925819896125626253319 (1920) (.node 1208925820177592013029385 (288) (.node 1208925820459066989740037 (-816) (.node 1208925820740533376516103 (30) (.node 1208944266358728654061577 (-4224) (.node 1208944266640203630772229 (960) (.node 1208944266921670017548295 (3008) (.node 1208962713102806658580487 (800) (.node 2417851639229284119216135 (-1920) (.node 2417851639510750505992201 (-576) (.node 2417851639792225482702853 (1536) (.node 2417851640073691869478919 (-120) (.node 2417870086254828510511111 (-2976) (.node 3626777458843908998955017 (384) (.node 3626777459125383975665669 (-960) (.node 3626777459406850362441735 (240) (.node 3626795905587987003473927 (896) (.node 4835703278740008855404551 (-240) (.node 6044629098073167348367367 (96) (.node 340282366920938463463374888923924791303 (768) (.node 340282366920938463463375451865288278021 (-96) (.node 340282366920938463481821351526952599561 (-7680) (.node 340282366920938463481821633001929310213 (4992) (.node 340282366920938463481821914468316086279 (3424) (.node 340282366920938463500268095604957118471 (21120) (.node 340282366920939672389194222082417754119 (-1536) (.node 340282366920939672389194785023781240837 (384) (.node 340282366920939672407640966160422273029 (-7680) (.node 340282366920939672407641247626809049095 (-10112) (.node 340282366920940881315014118182274203653 (-384) (.node 340282366920940881333460580785302011911 (6528) (.node 680564733841876926945195958958720811013 (-3072) (.node 680564733841876926945196240425107587079 (-1536) (.node 680564733841878135871015573583600549895 (3072) (.node 497323236409786642155382248146820840100456150797347717440463976893159497294029827080199 (-512) (.node 497323236409786642155382248146820840100456150797347717440463978102085316627188320043015 (1024) (.node 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586501069468331933703 (768) (.node 601226901190101306339707032778070279008174732520529886901066488712245510429339761526708152512320402626824896519 (-1536) (.node 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884934087832193856438279 (768) (.node 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266256093859907165352349401095 (-1536) (.node 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903453464904073223 (-768) (.node 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280139040361722786623397036039 (1536) .nil)))))))))))))))))))))))))))))))))))))))))))))))))))⟩⟩⟩
noncomputable def pnum321 : List Node := [zflux10, zvel221, zflux11, zvel211, zvel201, zflux20, zflux21, zvel111, zflux22, zvel101, zflux32, zvel321, zb, zpos331, za, zpos311]
noncomputable def dnum321 : Data := ⟨true,0,0,1,.nil⟩
theorem anum321 : znum321.frame.check (run pnum321 (emit znum321.slot)) dnum321=true := by decide +kernel

noncomputable def zmag321 : Node := ⟨(.mag 3 2 1), ⟨3,0,⟨true,2,1,24,(.node 6277101735386680763835789423207666416102355725939011223554 (12) (.node 6277101735386680763835789423207667625028175059097504186370 (-24) (.node 411376139330301510538742295639337626245683966408676440813862914 (-3) (.node 411376139330301510538742295639337626246892892228009599306825730 (6) (.node 115792089237316195423570985008687907853269984665640564039457584289392401317890 (3) (.node 115792089237316195423570985008687907853269984665640565248383403622550894280706 (-6) (.node 2135987035920910082395021706169552114602704522356652769947041607822219725780640550304437063647234 (-3) (.node 2135987035920910082395021706169552114602704522356652769947041607822219726989566369637595556610050 (6) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843333770412034 (8) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948760059104751868878161707010 (-2) (.node 139984046386112763159840142535527767382602843577165595931249318810236991948761268030571202036654669826 (4) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212721977722929154 (3) (.node 9173994463960286046443283581208347763186259956673124494950355357547691504353939233489000032055136215891970 (-6) .nil)))))))))))))⟩,⟨true,9,6,6144,(.node 25769803785 (1536) (.node 562967133290503 (-960) (.node 844433520066569 (-48) (.node 1407374883553287 (-3) (.node 18446744103774322695 (11520) (.node 18447025570161098761 (4032) (.node 18447588511524585479 (-872) (.node 36893769648165617671 (-5680) (.node 1208925819896125626253319 (3456) (.node 1208925820177592013029385 (288) (.node 1208925820740533376516103 (30) (.node 1208944266358728654061577 (-4224) (.node 1208944266921670017548295 (3008) (.node 1208962713102806658580487 (800) (.node 2417851639229284119216135 (-3072) (.node 2417851639510750505992201 (-576) (.node 2417851640073691869478919 (-120) (.node 2417870086254828510511111 (-2976) (.node 3626777458843908998955017 (384) (.node 3626777459406850362441735 (240) (.node 3626795905587987003473927 (896) (.node 4835703278740008855404551 (-240) (.node 6044629098073167348367367 (96) (.node 340282366920938463463374888923924791303 (1536) (.node 340282366920938463481821351526952599561 (-7680) (.node 340282366920938463481821914468316086279 (3424) (.node 340282366920938463500268095604957118471 (21120) (.node 340282366920939672389194222082417754119 (-3072) (.node 340282366920939672407641247626809049095 (-10112) (.node 340282366920940881333460580785302011911 (6528) (.node 680564733841876926945196240425107587079 (-1536) (.node 680564733841878135871015573583600549895 (3072) (.node 1766847064778384329583297500742918515827483896875618958121887693449199623 (-1536) (.node 1766847064778384329583297500742918515827483896876827883941220851942162439 (3072) (.node 497323236409786642155382248146820840100456150797347717440463976893159497294029827080199 (-512) (.node 497323236409786642155382248146820840100456150797347717440463978102085316627188320043015 (1024) (.node 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586501069468331933703 (768) (.node 601226901190101306339707032778070279008174732520529886901066488712245510429339761526708152512320402626824896519 (-1536) (.node 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884934087832193856438279 (768) (.node 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266256093859907165352349401095 (-1536) (.node 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903453464904073223 (-768) (.node 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280139040361722786623397036039 (1536) .nil))))))))))))))))))))))))))))))))))))))))))⟩⟩⟩
noncomputable def pmag321 : List Node := [znum321, zmass10, zmag221, zmass11, zmag211, zmag201, zmass20, zmass21, zmag111, zmass22, zmag101, zmass32]
noncomputable def dmag321 : Data := ⟨true,0,0,1,.nil⟩
theorem amag321 : zmag321.frame.check (run pmag321 (emit zmag321.slot)) dmag321=true := by decide +kernel

end QSR.Integration.LiveSx.StepGp.UpperGr
