import LargeW1m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {x y z l a b : K} {n : ℕ}

noncomputable def OrdersW1m (O : ValuationSubring K) (x y z : K) : Prop :=
  OrderW1m O x y z 5 (face0W1l x y z) ∧ OrderW1m O x y z 6 (face1W1l x y z) ∧
    OrderW1m O x y z 7 (face2W1l x y z)

theorem compareW1m (sx : Reduces O x 0) (sy : Reduces O y 0) (sz : Reduces O z 0) (nz : z≠0)
    (p : OrdersW1m O x y z) : LoweringW1l O x y z := by
  refine ⟨fun ex ey => ?_,?_⟩
  · have h : Reduces O (z^4/z) 0 := by
      rw [show z^4=z^3*z by ring,mul_div_cancel_right₀ _ nz]
      exact posPowerW1m sz (by decide)
    exact largeW1m sx sy sz sz nz nz (by rw [ex,zero_div];exact O.zero_mem)
      (by rw [ey,zero_div];exact O.zero_mem) h p.1
  intro l nl w hx hy
  have sl : Reduces O l 0 := w.elim (fun e => e.symm ▸ sx) (fun e => e.symm ▸ sy)
  constructor
  · intro big
    obtain ⟨c,one,_,s⟩ := pole_inverse big
    have h : Reduces O (l^4/z) 0 := by
      rw [← inv_div]
      exact ⟨c,eq_inv_of_mul_eq_one_left one,s⟩
    exact largeW1m sx sy sz sl nz nl hx hy h p.1
  intro hz
  exact ⟨divideW1m sl nl hx hy hz p.1,divideW1m sl nl hx hy hz p.2.1,divideW1m sl nl hx hy hz p.2.2⟩

theorem failW1m (co : ConstantsIn O) (sx : Reduces O x 0) (sy : Reduces O y 0)
    (sz : Reduces O z 0) (nz : z≠0) : ¬OrdersW1m O x y z :=
  fun p => noBoundsW1l co nz (compareW1m sx sy sz nz p)

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {η : K}


noncomputable def EndW1m (h : Ready u m) : Prop :=
  ∀ O : ValuationSubring K, (∀ z ∈ FW1g h, z∈O) → Reduces O (k h)⁻¹ 0 → U h∉O →
    let e := (U h)⁻¹
    let x := e * X h
    let y := e * δ (inc (torsion h)) / inc (torsion h)
    let z := e * k h^4 / (2*(realInclusion m.a)^2)
    ¬ OrdersW1m O x y z

theorem endW1m (t : TestW1l h) : EndW1m h := by
  intro O base st u
  obtain ⟨sx,sy,sz,nz,no⟩ := t O base st u
  exact fun bound => no (compareW1m sx sy sz nz bound)

end QSR.Integration.Ord.AxisField.Lower
