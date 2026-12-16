import DataC2h
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000

variable {F : Type} [Field F] {O : ValuationSubring F}
variable {p t m e : F} {P T M E : ResidueField O}

theorem movC2h (hp : Reduces O p P) (ht : Reduces O t T) :
    Reduces O (C2h p t) (C2h P T) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  refine ⟨C2h p0 t0,?_,?_⟩
  · change O.subtype (C2h p0 t0) = _
    simp only [C2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt]
  · simp only [C2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt]

theorem movCrev2h (hp : Reduces O p P) (ht : Reduces O t T) :
    Reduces O (Crev2h p t) (Crev2h P T) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  refine ⟨Crev2h p0 t0,?_,?_⟩
  · change O.subtype (Crev2h p0 t0) = _
    simp only [Crev2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt]
  · simp only [Crev2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt]

theorem movCA2h (hp : Reduces O p P) (ht : Reduces O t T) :
    Reduces O (CA2h p t) (CA2h P T) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  refine ⟨CA2h p0 t0,?_,?_⟩
  · change O.subtype (CA2h p0 t0) = _
    simp only [CA2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt]
  · simp only [CA2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt]

theorem movCN2h (hp : Reduces O p P) (ht : Reduces O t T) :
    Reduces O (CN2h p t) (CN2h P T) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  refine ⟨CN2h p0 t0,?_,?_⟩
  · change O.subtype (CN2h p0 t0) = _
    simp only [CN2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt]
  · simp only [CN2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt]

theorem movCL2h (hp : Reduces O p P) (ht : Reduces O t T) :
    Reduces O (CL2h p t) (CL2h P T) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  refine ⟨CL2h p0 t0,?_,?_⟩
  · change O.subtype (CL2h p0 t0) = _
    simp only [CL2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt]
  · simp only [CL2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt]

theorem movCd2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) (he : Reduces O e E) :
    Reduces O (Cd2h p t m e) (Cd2h P T M E) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  obtain ⟨m0,vm,wm⟩ := hm
  change O.subtype m0 = _ at vm
  obtain ⟨e0,ve,we⟩ := he
  change O.subtype e0 = _ at ve
  refine ⟨Cd2h p0 t0 m0 e0,?_,?_⟩
  · change O.subtype (Cd2h p0 t0 m0 e0) = _
    simp only [Cd2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt,vm,ve]
  · simp only [Cd2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt,wm,we]

theorem movCdd2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) (he : Reduces O e E) :
    Reduces O (Cdd2h p t m e) (Cdd2h P T M E) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  obtain ⟨m0,vm,wm⟩ := hm
  change O.subtype m0 = _ at vm
  obtain ⟨e0,ve,we⟩ := he
  change O.subtype e0 = _ at ve
  refine ⟨Cdd2h p0 t0 m0 e0,?_,?_⟩
  · change O.subtype (Cdd2h p0 t0 m0 e0) = _
    simp only [Cdd2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt,vm,ve]
  · simp only [Cdd2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt,wm,we]

theorem movobsC2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) (he : Reduces O e E) :
    Reduces O (obs2h p t m e) (obs2h P T M E) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  obtain ⟨m0,vm,wm⟩ := hm
  change O.subtype m0 = _ at vm
  obtain ⟨e0,ve,we⟩ := he
  change O.subtype e0 = _ at ve
  refine ⟨obs2h p0 t0 m0 e0,?_,?_⟩
  · change O.subtype (obs2h p0 t0 m0 e0) = _
    simp only [obs2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,vp,vt,vm,ve]
  · simp only [obs2h,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,wp,wt,wm,we]


end QSR.Integration.Ord.AxisField.Lower
