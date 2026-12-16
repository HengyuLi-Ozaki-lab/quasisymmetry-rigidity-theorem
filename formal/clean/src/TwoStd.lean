import SheetStd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat

variable {x y : K}

theorem vanishes (tx : Transcendental ℂ x) (ny : y∉IntermediateField.adjoin ℂ {x})
    (sq : y^2∈IntermediateField.adjoin ℂ {x}) (b a c : ℝ)
    (read : ∀ P : ValuationSubring K, ConstantsIn P → Reduces P (x-realInclusion b) 0 →
      Reduces P (realInclusion a*y+realInclusion c) 0) : c=0 := by
  let F := IntermediateField.adjoin ℂ {x}
  let L := IntermediateField.adjoin F {y}
  obtain ⟨_,O,co,s⟩ := finite_fibre tx (b:ℂ)
  obtain ⟨f,hf⟩ := twist F ny sq
  let U := O.comap f.toRingHom
  obtain ⟨P,hP⟩ := extend_val U (algebraMap L K)
  have cmp (z:F) : (z:K)∈O ↔ (z:K)∈P := by
    have pc : ((algebraMap F L z:L):K)∈P ↔ f (algebraMap F L z)∈O := (hP (algebraMap F L z)).symm
    rw [AlgHom.commutes] at pc
    exact pc.symm
  have cp : ConstantsIn P := fun i => (cmp (algebraMap ℂ F i)).mp (co i)
  have ix : x-realInclusion b∈F :=
    F.sub_mem (IntermediateField.mem_adjoin_simple_self ℂ x) (F.algebraMap_mem (b:ℂ))
  have t := read P cp ((same_base cmp ⟨_,ix⟩).mp s)
  let A := algebraMap ℂ F (a:ℂ)
  let C := algebraMap ℂ F (c:ℂ)
  let e : L := algebraMap F L A * IntermediateField.AdjoinSimple.gen F y + algebraMap F L C
  have g := (small_map P (algebraMap L K) hP (x:=e)).mpr t
  have m := (small_map O f.toRingHom (O:=U) (fun _ => Iff.rfl)).mp g
  change Reduces O (f e) 0 at m
  unfold e at m
  rw [map_add,map_mul,AlgHom.commutes,AlgHom.commutes,hf] at m
  change Reduces O (realInclusion a * -y + realInclusion c) 0 at m
  have v := (read O co s).add m
  rw [show realInclusion a*y+realInclusion c+(realInclusion a * -y + realInclusion c) =
      realInclusion (2*c) by rw [map_mul,map_ofNat];ring,zero_add] at v
  have cf := (putConstant co).injective ((co.specialize ((2*c:ℝ):ℂ)).unique (by rwa [map_zero]))
  exact (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp cf)).resolve_left (by norm_num)

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
