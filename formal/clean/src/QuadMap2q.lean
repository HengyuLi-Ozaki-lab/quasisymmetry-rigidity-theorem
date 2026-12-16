import Quad2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000

theorem map_quad2q {F G : Type} [CommRing F] [CommRing G] (f : F →+* G) (u t w A j v L R h n X Y DX : F) :
    f (quad2q u t w A j v L R h n X Y DX) = quad2q (f u) (f t) (f w) (f A) (f j) (f v) (f L) (f R) (f h) (f n) (f X) (f Y) (f DX) := by
  simp only [quad2q,map_mul,map_sub,map_pow,map_add,map_ofNat,map_neg]

theorem residue_quad2q {O : ValuationSubring K} {u t w A j v L R h n X Y DX : K}
    {u₀ t₀ w₀ A₀ j₀ v₀ L₀ R₀ h₀ n₀ X₀ Y₀ DX₀ : ResidueField O}
    (ru : Reduces O u u₀)
    (rt : Reduces O t t₀)
    (rw : Reduces O w w₀)
    (rA : Reduces O A A₀)
    (rj : Reduces O j j₀)
    (rv : Reduces O v v₀)
    (rL : Reduces O L L₀)
    (rR : Reduces O R R₀)
    (rh : Reduces O h h₀)
    (rn : Reduces O n n₀)
    (rX : Reduces O X X₀)
    (rY : Reduces O Y Y₀)
    (rDX : Reduces O DX DX₀) :
    Reduces O (quad2q u t w A j v L R h n X Y DX) (quad2q u₀ t₀ w₀ A₀ j₀ v₀ L₀ R₀ h₀ n₀ X₀ Y₀ DX₀) := by
  obtain ⟨u,rfl,rfl⟩ := ru
  obtain ⟨t,rfl,rfl⟩ := rt
  obtain ⟨w,rfl,rfl⟩ := rw
  obtain ⟨A,rfl,rfl⟩ := rA
  obtain ⟨j,rfl,rfl⟩ := rj
  obtain ⟨v,rfl,rfl⟩ := rv
  obtain ⟨L,rfl,rfl⟩ := rL
  obtain ⟨R,rfl,rfl⟩ := rR
  obtain ⟨h,rfl,rfl⟩ := rh
  obtain ⟨n,rfl,rfl⟩ := rn
  obtain ⟨X,rfl,rfl⟩ := rX
  obtain ⟨Y,rfl,rfl⟩ := rY
  obtain ⟨DX,rfl,rfl⟩ := rDX
  exact ⟨quad2q u t w A j v L R h n X Y DX,map_quad2q O.subtype u t w A j v L R h n X Y DX,map_quad2q (residue O) u t w A j v L R h n X Y DX⟩

end QSR.Integration.Ord.AxisField.Lower
