import Actual135
import Rows135
import Finish135
import Cubic135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} {η : K}

theorem ban135 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ : ResidueField O} {i : ℂ}
    (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (nx : X h ≠ 0) (sm : Reduces O (η/(k h)⁻¹^2) 0)
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (drifts : Drifts101 h O i d u₁ z₂ u₂)
    (sol : InChart102 h O i (putConstant co (m.a:ℂ)) d u₁ z₂ γ)
    (v0 : z₂/d^2=0) (t0 : u₁/d=0) (g0 : putConstant co (m.a:ℂ)*γ/(2*d)=0) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
      (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
    T ≠ 0 → Reduces O T 0 → Reduces O (G/T) 0 → Reduces O (E/T^2) 0 →
    False := by
  intro a A Z J ρ E T V U F L G σ nonT redT redY redZ
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨s,α,β,c,rv,rx,rz,unit⟩ := actual135 h r rows st tan hw hu nx sm chart pt drive
    drifts sol v0 t0 g0 nonT redT redY redZ
  have ng : G ≠ 0 := (rates130 h r chart).1
  have ne : E ≠ 0 := drive.2.2.1
  have nd : d ≠ 0 := chart.2.2.2.2.1
  have nz : Z ≠ 0 := chart.2.2.2.2.2.2.2.2.2.2.1
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have na : a ≠ 0 := (map_ne_zero _).mpr m.a_ne
  have nd₀ : 1/(A*Z) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero nA nz)
  have nz₀ : E/G^2 ≠ 0 := div_ne_zero ne (pow_ne_zero _ ng)
  obtain ⟨hp,hm,hn⟩ := three_rows135 h r (σ:=σ) c rows na nA nd₀ nz₀
    (substitution133 h r chart)
  have mem (j : ℕ) (hj : j < 12 ∨ 17 < j) : σ j ∈ O := by
    have ok := c.mem j hj
    change extend133 h r σ j ∈ O at ok
    by_cases b : j < 26
    · rwa [extend133,if_pos b] at ok
    · have zero : σ j = 0 := by
        unfold σ slots131
        repeat rw [if_neg (by omega)]
      rw [zero]; exact O.zero_mem
  have jets (j : ℕ) (lo : 14 ≤ j) (hi : j ≤ 17) : (G/T)*σ j ∈ O := by
    have ok := c.jets j lo hi
    change (G/T)*extend133 h r σ j ∈ O at ok
    rwa [extend133,if_pos (by omega : j < 26)] at ok
  let side : Side135 O σ T (G/T) (E/T^2) s :=
    ⟨mem,jets,c.sq,c.nt,c.ny,c.gt,c.xy,c.zy,c.st,c.sy,c.sz,c.sa,c.sj,c.iy,c.iz⟩
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have nr : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have mi : ∀ j, σ j ∈ intrinsic h := (memory131 h r chart).1
  have scale : Reduces O (η/ρ) d := (lifts102 h r chart pt).1
  obtain ⟨cc,ss⟩ := cubic135 h co tan nd scale mi side ra nr (actual_drive131 h r chart) hp hm hn
  exact finish135 h co tan nd scale mi side (actual_drive131 h r chart) rv rx rz unit hp ss cc

end QSR.Integration.Ord.AxisField.Lower
