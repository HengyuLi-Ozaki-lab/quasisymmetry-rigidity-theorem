import Solve102
import JRate103
import Product103
import Data103
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η ρ T V G B E : K}
    {t v g b d : ResidueField O}

theorem diff103 (co : ConstantsIn O) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d) (ne : E ≠ 0)
    (rate : ρ*δ E=(1-(V-1))*E)
    (rv : Reduces O V v) (rt : Reduces O T t) (rg : Reduces O G g)
    (mE : E ∈ intrinsic h) (mV : V ∈ intrinsic h)
    (mT : T ∈ intrinsic h) (mG : G ∈ intrinsic h)
    (dt : Pair74 h O η 1 t (d*(-(1+t)*(v+t+g)+t*g)))
    (db : Pair74 h O η 1 (v+t+g) (d*(-(1+t+2*(v-1))*(v+t+g))))
    (dg : Pair74 h O η 1 g (d*(-(v-1+t)*g)))
    (sol : Solved102 O ρ E T V G t v g) :
    Reduces O (G*(V-1)*(V+T+G+T)/E) (next103 v (v+t+g) t g) := by
  let M := 2*(V+T+G)+G*T+2*T*(T+1)
  have m2 : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have mB := add_mem (add_mem mV mT) mG
  have mM : M ∈ intrinsic h := add_mem (add_mem (mul_mem m2 mB) (mul_mem mG mT))
    (mul_mem (mul_mem m2 mT) (add_mem mT (one_mem _)))
  have mem := div_mem (mul_mem (sub_mem mV (one_mem _)) mM) mE
  obtain ⟨rx,ry,rz,rj⟩ := sol
  have dj := jrate103 h co dt db dg
  have dpm := transport102 h tan nd scale ne rate rv mem rj dj
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have r3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have r4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have rb := (rv.add rt).add rg
  have rp := rv.sub (Reduces.one O)
  have rm := ((r2.mul rb).add (rg.mul rt)).add ((r2.mul rt).mul (rt.add (Reduces.one O)))
  have rc := ((r2.mul ry).add (rz.mul rt)).add (((rg.add (r4.mul rt)).add r2).mul rx)
  have rel := (((((ry.sub rx).sub rz).mul rm).add (rp.mul rc)).sub
    (((r4.mul rb).sub (r3.mul rg)).mul rj)).sub dpm
  rw [product103 (ρ:=ρ) (T:=T) (V:=V) (G:=G) rfl ne]
  exact rel

end QSR.Integration.Ord.AxisField.Lower

