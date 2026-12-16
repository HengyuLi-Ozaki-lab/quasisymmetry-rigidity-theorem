import DefsAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


def Profile (O : ValuationSubring K) (η r z x y T W L J : K)
    (n t w l j i : ResidueField O) : Prop :=
  ∃ (N : K) (F : ResidueField O), F≠0 ∧
    Reduces O (N*(η*r)) F ∧
    Reduces O (N*(x-px z r-η*ax z T W L J)) (a₁ n t w l j i*F) ∧
    Reduces O (N*(y-py z r-η*ay z T W L J)) (u₁ n t w l j i*F) ∧
    Reduces O (N*r^3) (c₁ n t*F)

def Ratio (h : Ready u m) (s : ℂ) : K := shift h s/(4*centre h s^2)

def Derived (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O) (s : ℂ)
    (r : Remaining) (n t w : ResidueField O) : Prop :=
  let η := (X h)⁻¹
  let T := η*k h^2
  let S := algebraMap ℂ K s
  let a := realInclusion m.a
  let K₀ := realInclusion r.K₀
  let lam := realInclusion m.lam
  let σ := putConstant co s
  let α := putConstant co (m.a:ℂ)
  let β := putConstant co (m.lam:ℂ)
  let κ := putConstant co (r.K₀:ℂ)
  Profile O η (Ratio h s) (centre h s) (P h+2) (η*δ (P h)) T (W h) (S/T^2)
    (a*(K₀-4*lam)/S) n t w (σ/t^2) (α*(κ-4*β)/σ) (α*β/σ)

end QSR.Integration.Ord.AxisField.Lower.MixedAK
