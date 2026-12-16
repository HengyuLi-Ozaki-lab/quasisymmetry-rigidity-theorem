import PairNodesW1e
import PairRatioW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B₀ u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B₀ Ψ}
    {h : Ready u₀ mark} {O : ValuationSubring K} {η : K}

theorem pairsW1e (h : Ready u₀ mark) (dk : δ (k h) ≠ 0) (co : ConstantsIn O)
    {u d f m y z t : ResidueField O}
    (ru : Reduces O (k h^3*(δ (j h)/δ (k h))) u)
    (rd : Reduces O (k h^4*(δ (δ (j h)/δ (k h))/δ (k h))) d)
    (rf : Reduces O (k h^5*(δ (δ (δ (j h)/δ (k h))/δ (k h))/δ (k h))) f)
    (rm : Reduces O (k h^6*(δ (δ (δ (δ (j h)/δ (k h))/δ (k h))/δ (k h))/δ (k h))) m)
    (ry : Reduces O (((δ (k h))⁻¹)^2*(k h*δ^[2] (k h))) y)
    (rz : Reduces O (((δ (k h))⁻¹)^3*(k h^2*δ^[3] (k h))) z)
    (rt : Reduces O (((δ (k h))⁻¹)^4*(k h^3*δ^[4] (k h))) t)
    (nu : u ≠ 0) :
    let η := k h*(δ (k h))⁻¹
    let Z := u/2
    let p := y-1
    let c := p+3+d/u
    let q := y+z-2*y^2
    let Q := t-(3*y-2)*z-(4*y-1)*q
    let e := q+f/u-(d/u)*(d/u-1)
    let E := Q+m/u-(3*d/u-3)*(e-q)-(d/u)*(d/u-1)*(d/u-2)
    Pair74 h O η 1 Z (Z*(c-p)) ∧ Pair74 h O η 1 p q ∧ Pair74 h O η 1 c e ∧
    Pair74 h O η 1 q Q ∧ Pair74 h O η 1 e E := by
  obtain ⟨py,pz⟩ := derivYW1e h dk co ry rz rt
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have mj : j h ∈ intrinsic h := (intrinsic_jets h 0).2
  have mx := intrinsic_stable h _ mk
  have ma : δ (j h)/δ (k h) ∈ intrinsic h := div_mem (intrinsic_stable h _ mj) mx
  have mb : δ (δ (j h)/δ (k h))/δ (k h) ∈ intrinsic h := div_mem (intrinsic_stable h _ ma) mx
  have mc : δ (δ (δ (j h)/δ (k h))/δ (k h))/δ (k h) ∈ intrinsic h :=
    div_mem (intrinsic_stable h _ mb) mx
  have pu := derivUW1e h dk ma 3 ru rd
  have pd := derivUW1e h dk mb 4 rd rf
  have pf := derivUW1e h dk mc 5 rf rm
  simp only [Nat.cast_ofNat] at pu pd pf
  exact derivRatioW1e co pu pd pf py pz nu

end QSR.Integration.Ord.AxisField.Lower

