import Final2f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 75000000
set_option maxRecDepth 65000

def xCode2g : Term55 := .sub X74 W74
def yCode2g : Term55 := .mul (.pow (.atom 0) 2) s73

def radialCode2g (u : Term55) : Term55 :=
  .sub (.add (.mul u u.der.der) (.pow u.der 2)) (.mul (.mul (.mul (.lit 2) X74) u) u.der)

def topP2g : Term55 :=
  .add (.mul (.mul (.lit 8) (.pow (.atom 2) 2)) (radialCode2g xCode2g))
    (.mul (.lit 2) (radialCode2g yCode2g))

def secondP2g : Term55 :=
  let u := xCode2g
  let v := yCode2g
  let q := Term55.pow (.atom 2) 2
  let c := Term55.add (.mul (.mul (.lit 4) q) (.pow u 2)) (.pow v 2)
  let d := Term55.add (.mul (.mul (.mul (.lit 4) q) u) u.der) (.mul v v.der)
  .add (.mul (.mul (.mul (.lit 2) q) (.pow (.atom 0) 2)) u.der)
    (.mul W74 (.add (.mul u c) (.mul (.lit 5) d)))

def topH2g : Term55 :=
  let u := xCode2g
  let v := yCode2g
  let a := Term55.mul (.mul (.lit 2) (.pow u 2)) v.der.der
  let b := Term55.mul (.mul (.mul (.lit 2) u) u.der) v.der
  let c := Term55.mul (.mul (.mul (.lit 2) u) u.der.der) v
  let d := Term55.mul u v.der.der.der
  let e := Term55.mul (.mul (.lit 2) (.pow u.der 2)) v
  let f := Term55.mul u.der v.der.der
  let g := Term55.mul u.der.der v.der
  let i := Term55.mul u.der.der.der v
  .mul (.neg (.mul (.lit 8) (.pow (.atom 2) 2)))
    (.add (.add (.add a b) (.sub d c)) (.sub (.sub f e) (.add g i)))

def secondH2g : Term55 :=
  let u := xCode2g
  let v := yCode2g
  let q := Term55.pow (.atom 2) 2
  let c := Term55.add (.mul (.mul (.lit 4) q) (.pow u 2)) (.pow v 2)
  let a := Term55.mul (.mul (.lit 8) (.pow u 2)) v
  let b := Term55.mul (.mul (.lit 2) u) v.der
  let d := Term55.mul (.mul (.lit 4) u.der) v
  let f := Term55.mul (.mul (.lit 13) c) v.der
  let g := Term55.mul (.mul (.lit 24) u) (.sub (.mul u.der v) (.mul u v.der))
  let j := Term55.mul (.lit 20) (.sub (.mul u v.der.der) (.mul u.der.der v))
  .add (.mul (.mul (.mul (.lit 2) q) (.pow (.atom 0) 2))
    (.add (.add a b) (.sub d v.der.der))) (.mul W74 (.add f (.mul q (.add g j))))

def remP2g : Term55 := .sub P81 (.add topP2g secondP2g)
def remH2g : Term55 := .sub HP74 (.add topH2g secondH2g)

end QSR.Integration.Ord.AxisField.Lower
