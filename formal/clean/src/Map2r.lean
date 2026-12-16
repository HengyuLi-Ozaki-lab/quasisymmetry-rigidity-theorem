import Top2r
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

noncomputable def high2r {F : Type} [CommRing F] (a b l r5 r6 r7 r8 s u t w X Y B z : F) : F :=
  H52r a b l r5 r6 r7 r8 s u t w X Y B z+B*r42r a b l r5 r6 r7 r8 s u t w X Y B z

theorem map_high2r {F G : Type} [CommRing F] [CommRing G] (f : F →+* G) (a b l r5 r6 r7 r8 s u t w X Y B z : F) :
    f (high2r a b l r5 r6 r7 r8 s u t w X Y B z) = high2r (f a) (f b) (f l) (f r5) (f r6) (f r7) (f r8) (f s) (f u) (f t) (f w) (f X) (f Y) (f B) (f z) := by
  simp only [high2r,H52r,r42r,map_mul,map_sub,map_pow,map_add,map_ofNat,map_neg]

theorem high_reduces2r {O : ValuationSubring K} (η a b l r5 r6 r7 r8 s u t w X Y B : K)
    (tiny : Reduces O η 0)
    (ha : a∈O)
    (hb : b∈O)
    (hl : l∈O)
    (hr5 : r5∈O)
    (hr6 : r6∈O)
    (hr7 : r7∈O)
    (hr8 : r8∈O)
    (hs : s∈O)
    (hu : u∈O)
    (ht : t∈O)
    (hw : w∈O)
    (hX : X∈O)
    (hY : Y∈O)
    (hB : B∈O) :
    Reduces O (high2r a b l r5 r6 r7 r8 s u t w X Y B (4*u+η*B) - headTwo2q a b l r5 r6 r7 r8 s u t w X Y B) 0 := by
  let a₀ : O := ⟨a,ha⟩
  let b₀ : O := ⟨b,hb⟩
  let l₀ : O := ⟨l,hl⟩
  let r5₀ : O := ⟨r5,hr5⟩
  let r6₀ : O := ⟨r6,hr6⟩
  let r7₀ : O := ⟨r7,hr7⟩
  let r8₀ : O := ⟨r8,hr8⟩
  let s₀ : O := ⟨s,hs⟩
  let u₀ : O := ⟨u,hu⟩
  let t₀ : O := ⟨t,ht⟩
  let w₀ : O := ⟨w,hw⟩
  let X₀ : O := ⟨X,hX⟩
  let Y₀ : O := ⟨Y,hY⟩
  let B₀ : O := ⟨B,hB⟩
  let η₀ : O := ⟨η,as_member tiny⟩
  have e : residue O η₀=0 := (Reduces.self η₀).unique tiny
  let z₀ := 4*u₀+η₀*B₀
  refine ⟨high2r a₀ b₀ l₀ r5₀ r6₀ r7₀ r8₀ s₀ u₀ t₀ w₀ X₀ Y₀ B₀ z₀ - high2r a₀ b₀ l₀ r5₀ r6₀ r7₀ r8₀ s₀ u₀ t₀ w₀ X₀ Y₀ B₀ (4*u₀),?_,?_⟩
  · change O.subtype (high2r a₀ b₀ l₀ r5₀ r6₀ r7₀ r8₀ s₀ u₀ t₀ w₀ X₀ Y₀ B₀ z₀ - high2r a₀ b₀ l₀ r5₀ r6₀ r7₀ r8₀ s₀ u₀ t₀ w₀ X₀ Y₀ B₀ (4*u₀)) = _
    rw [map_sub,map_high2r,map_high2r,← five2r]
    unfold z₀ high2r
    rw [map_add,map_mul,map_mul,map_ofNat]
    <;> rfl
  · unfold z₀
    rw [map_sub,map_high2r,map_high2r,map_add,map_mul,map_mul,map_ofNat,e,zero_mul,add_zero,sub_self]

end QSR.Integration.Ord.AxisField.Lower
