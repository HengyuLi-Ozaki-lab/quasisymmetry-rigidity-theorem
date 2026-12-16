import OffsetW1j
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 60000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K} {R : ResidueField O}

theorem shearJetsW1j :
    let t := (k h)⁻¹
    let c := q68 h
    let w := W h
    let x := X h
    let v := V76 h
    δ (t^2) = -2*x*t^2 ∧
    δ w = w1J c w t v ∧
    δ (δ w) = w2J c w t x v (δ v) ∧
    δ (δ (δ w)) = w3J c w t x (δ x) v (δ v) (δ (δ v)) := by
  intro t c w x v
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dt : δ (t^2) = -2*x*t^2 := by
    dsimp only [t,x,X]
    rw [Derivation.leibniz_pow,Derivation.leibniz_inv,nsmul_eq_mul,smul_eq_mul,smul_eq_mul]
    norm_num
    field_simp
  have dc : δ c = 0 := by
    dsimp only [c,q68]
    rw [Derivation.leibniz,Derivation.map_algebraMap,Derivation.map_algebraMap]
    simp
  have d2 : δ (2:K) = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have a : δ w = w1J c w t v := by
    dsimp only [w,v,c,t,w1J,V76,S74]
    field_simp
    ring
  have b : δ (δ w) = w2J c w t x v (δ v) := by
    have z := congrArg δ a
    unfold w1J at z
    rw [map_sub,map_sub,Derivation.leibniz,dt,Derivation.leibniz_pow,
      nsmul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,dc] at z
    rw [z,w2J,←a]
    norm_num
    ring
  refine ⟨dt,a,b,?_⟩
  have z := congrArg δ b
  rw [w2J,←a,map_sub,Derivation.leibniz,dt,map_sub,
    Derivation.leibniz,Derivation.leibniz,d2,Derivation.leibniz,Derivation.leibniz] at z
  simp only [smul_eq_mul,d2] at z
  rw [z,w3J,←b,←a]
  ring

theorem dOffsetW1j (C : ℂ) :
    let t := (k h)⁻¹
    let a := realInclusion m.a
    let c := q68 h
    let w := W h
    let x := X h
    let v := V76 h
    let L := offsetW1j h C
    let A := algebraMap ℂ K C
    δ L = δ v - A*(δ x-w1J c w t v) + 2*a^2*x*t^2 ∧
    δ (δ L) = δ (δ v) - A*(δ (δ x)-w2J c w t x v (δ v)) - a^2*(4*x^2-2*δ x)*t^2 ∧
    δ (δ (δ L)) = δ (δ (δ v)) - A*(δ (δ (δ x))-w3J c w t x (δ x) v (δ v) (δ (δ v))) -
      a^2*(-8*x^3+12*x*δ x-2*δ (δ x))*t^2 := by
  intro t a c w x v L A
  obtain ⟨dt,dw,ddw,dddw⟩ := shearJetsW1j h
  change δ (t^2) = -2*x*t^2 at dt
  have dA : δ A = 0 := Derivation.map_algebraMap _ _
  have da : δ (a^2) = 0 := by
    change δ ((algebraMap ℂ K (m.a:ℂ))^2) = 0
    rw [← map_pow,Derivation.map_algebraMap]
  have d2 : δ (2:K) = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have d4 : δ (4:K) = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
  have p : δ L = δ v - A*(δ x-δ w) + 2*a^2*x*t^2 := by
    change δ (v-A*(x-w)-a^2*t^2) = _
    simp only [map_sub,Derivation.leibniz,dt,dA,da,smul_eq_mul]
    ring
  have q : δ (δ L) = δ (δ v)-A*(δ (δ x)-δ (δ w))-a^2*(4*x^2-2*δ x)*t^2 := by
    rw [p]
    simp only [map_add,map_sub,Derivation.leibniz,dt,dA,da,d2,smul_eq_mul]
    ring
  have r : δ (δ (δ L)) = δ (δ (δ v))-A*(δ (δ (δ x))-δ (δ (δ w)))-
      a^2*(-8*x^3+12*x*δ x-2*δ (δ x))*t^2 := by
    rw [q]
    simp only [map_sub,Derivation.leibniz,dt,dA,da,d2,d4,smul_eq_mul]
    rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
    norm_num
    ring
  change δ w = w1J c w t v at dw
  change δ (δ w) = w2J c w t x v (δ v) at ddw
  change δ (δ (δ w)) = w3J c w t x (δ x) v (δ v) (δ (δ v)) at dddw
  rw [←dw,←ddw,←dddw]
  exact ⟨p,q,r⟩

end QSR.Integration.Ord.AxisField.Lower
