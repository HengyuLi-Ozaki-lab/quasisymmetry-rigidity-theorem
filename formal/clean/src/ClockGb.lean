import SmallGa
import MixGb
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGb
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r TraceGa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

structure Local (h : Ready u m) (O : ValuationSubring K) (e : K)
    (R b κ : ResidueField O) : Prop extends InputsGb h O e R 0 1 b where
  hk : Reduces O (k h) κ
  nz : κ≠0
  lg : LogW1e h O e
  pos : PosIW1i R
  strict : ∀ z∈intrinsic h, z≠0 → Reduces O z 0 → ∀ t, Reduces O (e*δ z/z) t → PosIW1i (-t)

theorem setup {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (out : mass h ∉ O) {κ : ResidueField O} (ik : Reduces O (k h) κ) (nz : κ≠0) :
    ∃ R b, Local h O (speed h) R b κ := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := speed h
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have nk := ik.nonzero nz
  have ny : mass h ≠ 0 := fun z => out (z.symm ▸ O.zero_mem)
  obtain ⟨ne,te,lg,all⟩ := local_clock gen rank r rows co out (as_member ik)
  have nd : δ (mass h) ≠ 0 := fun z => ne (by rw [speed,z,div_zero])
  have p : η*δ (mass h)/mass h=1 := by unfold η speed;rw [div_mul_cancel₀ _ nd,div_self ny]
  have mm := mass_mem h
  have me : η∈intrinsic h := div_mem mm (intrinsic_stable h _ mm)
  have st : Reduces O (mass h)⁻¹ 0 := (small_iff (inv_ne_zero ny)).mpr (by rw [inv_inv]; exact out)
  have fin := pole_finiteW0 gen rank co mm out
  have inc0 (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : z ∈ O := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    exact co c
  have de (z : K) (hz : z ∈ (⊥ : IntermediateField ℂ K)) : Reduces O (η * δ z) 0 := by
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hz
    rw [Derivation.map_algebraMap,mul_zero]
    exact Reduces.zero O
  have dt : Reduces O (η*δ ((mass h)⁻¹)/(mass h)⁻¹) (-1) := by
    rw [show η*δ ((mass h)⁻¹)/(mass h)⁻¹ = -(η*δ (mass h)/mass h) by
      rw [Derivation.leibniz_inv,smul_eq_mul];field_simp;ring,p]
    exact (Reduces.one O).neg
  have sl (z : K) (hz : z∈intrinsic h) (n₀ : z≠0) (sz : Reduces O z 0)
      (t : ResidueField O) (rt : Reduces O (η*δ z/z) t) : PosIW1i (-t) :=
    posIW1i (strictSlopeW1i (D:=δ) fin.1 fin.2.1 inc0 (inv_ne_zero ny) st rfl
      de lg all dt hz n₀ sz rt)
  obtain ⟨v,rv⟩ : ∃ v, Reduces O (η*δ η/η) v := ⟨_,Reduces.self (⟨_,lg _ me⟩:O)⟩
  have pv := sl _ me ne te v rv
  rw [mul_div_cancel_left₀ _ ne] at rv
  have hw := finite_ratio r rows co out (as_member ik) ne lg
  obtain ⟨b,hb⟩ : ∃ b, Reduces O (η * W h) b := ⟨_,Reduces.self (O:=O) ⟨_,hw⟩⟩
  have x : Reduces O (η * X h) 0 := by
    simpa only [zero_div, mul_div_assoc, X] using (all _ mk (as_member ik)).div ik nz
  have ow : W h∉O := fun q => out (O.toSubring.mul_mem (O.pow_mem (as_member ik) 2) q)
  have nw : W h≠0 := fun z => ow (z.symm ▸ O.zero_mem)
  have y : Reduces O (η * δ (W h) / W h) 1 := by
    have eq : η * δ (W h) / W h = η*δ (mass h)/mass h - (η*X h+η*X h) := by
      rw [Time0t.dm]
      unfold mass Time0t.U₀
      field_simp
      ring
    rw [eq,p]
    simpa only [add_zero,sub_zero] using (Reduces.one O).sub (x.add x)
  have iv : (k h)⁻¹∈O := by simpa only [one_div] using as_member ((Reduces.one O).div ik nz)
  refine ⟨-v,b,⟨⟨co,iv,ow,te,ne,me,all,?_,x,hb,y⟩,ik,nz,lg,pv,sl⟩⟩
  rwa [neg_neg]
end QSR.Integration.Ord.AxisField.Lower.ShearGb
