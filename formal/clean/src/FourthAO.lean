import NearAO
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OrderAO
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}

open TestAL
variable {x y z r T W L J H : K}

theorem bridge (x y z r T W L J H η : K) (nz : z≠0) (ne : η≠0) :
    let a := x-px z r-η*ax z T W L J
    let b := y-py z r-η*ay z T W L J
    let u := a*facX x y z r T W L J H + b*facY x y z r T W L J H
    let q := x/η*quaX x y z r T W L J H + y/η*quaY x y z r T W L J H + r/η*quaR x y z r T W L J H
    2*z^2*(u/η^2)=
      2*z^2*(comb x y z r T W L J H η/η^2-r^3/η^2*facC x y z r T W L J H)-q := by
  intro a b u q
  let l := x*quaX x y z r T W L J H + y*quaY x y z r T W L J H + r*quaR x y z r T W L J H
  have eq : q=l/η := by unfold q l; ring
  have h₁ := product1 x y z r T W L J H nz
  have ident : 2*z^2*(comb x y z r T W L J H η-u-r^3*facC x y z r T W L J H)=η*l := by
    unfold comb u a b l
    dsimp only
    rw [product0]
    linear_combination η*h₁
  rw [eq,show l/η=η*l/η^2 by rw [sq,←div_div,mul_div_cancel_left₀ _ ne],←ident]
  ring

theorem fourth (hz : z∈O) (nz : z≠0) (ne : η≠0)
    (ax₀ : x/η∈O) (ay₀ : y/η∈O) (ar : r/η∈O) (ac : r^3/η^2∈O)
    (fc : facC x y z r T W L J H∈O)
    (qx : quaX x y z r T W L J H∈O) (qy : quaY x y z r T W L J H∈O) (qr : quaR x y z r T W L J H∈O)
    (bound : comb x y z r T W L J H η/η^2∈O) :
    let a := x-px z r-η*ax z T W L J
    let b := y-py z r-η*ay z T W L J
    let u := a*facX x y z r T W L J H + b*facY x y z r T W L J H
    2*z^2*(u/η^2)∈O := by
  intro a b u
  rw [bridge x y z r T W L J H η nz ne]
  let R := O.toSubring
  have two : (2:K)∈O := by simpa using (Near.nat O η 2).base
  exact R.sub_mem (R.mul_mem (R.mul_mem two (R.pow_mem hz 2)) (R.sub_mem bound (R.mul_mem ac fc)))
    (R.add_mem (R.add_mem (R.mul_mem ax₀ qx) (R.mul_mem ay₀ qy)) (R.mul_mem ar qr))

end QSR.Integration.Ord.AxisField.Lower.OrderAO
