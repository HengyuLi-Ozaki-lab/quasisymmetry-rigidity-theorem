import Velocity2h
import MoveC2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

variable {F : Type} [Field F] {O : ValuationSubring F}
variable {p t m e : F} {P T M E : ResidueField O}

theorem movfirst2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) (he : Reduces O e E) :
    Reduces O (first2h p t m e) (first2h P T M E) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  obtain ⟨m0,vm,wm⟩ := hm
  change O.subtype m0 = _ at vm
  obtain ⟨e0,ve,we⟩ := he
  change O.subtype e0 = _ at ve
  refine ⟨first2h p0 t0 m0 e0,?_,?_⟩
  · change O.subtype (first2h p0 t0 m0 e0) = _
    simp only [first2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt,vm,ve]
  · simp only [first2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt,wm,we]

theorem movsecond2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) (he : Reduces O e E) :
    Reduces O (second2h p t m e) (second2h P T M E) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  obtain ⟨m0,vm,wm⟩ := hm
  change O.subtype m0 = _ at vm
  obtain ⟨e0,ve,we⟩ := he
  change O.subtype e0 = _ at ve
  refine ⟨second2h p0 t0 m0 e0,?_,?_⟩
  · change O.subtype (second2h p0 t0 m0 e0) = _
    simp only [second2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt,vm,ve]
  · simp only [second2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt,wm,we]

theorem movden2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) :
    Reduces O (den2h p t m) (den2h P T M) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  obtain ⟨m0,vm,wm⟩ := hm
  change O.subtype m0 = _ at vm
  refine ⟨den2h p0 t0 m0,?_,?_⟩
  · change O.subtype (den2h p0 t0 m0) = _
    simp only [den2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt,vm]
  · simp only [den2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt,wm]

theorem movfree2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) :
    Reduces O (free2h p t m) (free2h P T M) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  obtain ⟨m0,vm,wm⟩ := hm
  change O.subtype m0 = _ at vm
  refine ⟨free2h p0 t0 m0,?_,?_⟩
  · change O.subtype (free2h p0 t0 m0) = _
    simp only [free2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt,vm]
  · simp only [free2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt,wm]

theorem movrev2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) :
    Reduces O (rev2h p t m) (rev2h P T M) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  obtain ⟨m0,vm,wm⟩ := hm
  change O.subtype m0 = _ at vm
  refine ⟨rev2h p0 t0 m0,?_,?_⟩
  · change O.subtype (rev2h p0 t0 m0) = _
    simp only [rev2h,C2h,q3_2h,q2_2h,q1_2h,q0_2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt,vm]
  · simp only [rev2h,C2h,q3_2h,q2_2h,q1_2h,q0_2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt,wm]


end QSR.Integration.Ord.AxisField.Lower
