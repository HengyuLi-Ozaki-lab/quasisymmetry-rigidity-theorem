import DataH2h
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

theorem movH2h (hp : Reduces O p P) (ht : Reduces O t T) :
    Reduces O (H2h p t) (H2h P T) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  refine ⟨H2h p0 t0,?_,?_⟩
  · change O.subtype (H2h p0 t0) = _
    simp only [H2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,vp,vt]
  · simp only [H2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,wp,wt]

theorem movHrev2h (hp : Reduces O p P) (ht : Reduces O t T) :
    Reduces O (Hrev2h p t) (Hrev2h P T) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  refine ⟨Hrev2h p0 t0,?_,?_⟩
  · change O.subtype (Hrev2h p0 t0) = _
    simp only [Hrev2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,vp,vt]
  · simp only [Hrev2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,wp,wt]

theorem movHA2h (hp : Reduces O p P) (ht : Reduces O t T) :
    Reduces O (HA2h p t) (HA2h P T) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  refine ⟨HA2h p0 t0,?_,?_⟩
  · change O.subtype (HA2h p0 t0) = _
    simp only [HA2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,vp,vt]
  · simp only [HA2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,wp,wt]

theorem movHN2h (hp : Reduces O p P) (ht : Reduces O t T) :
    Reduces O (HN2h p t) (HN2h P T) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  refine ⟨HN2h p0 t0,?_,?_⟩
  · change O.subtype (HN2h p0 t0) = _
    simp only [HN2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,vp,vt]
  · simp only [HN2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,wp,wt]

theorem movHL2h (hp : Reduces O p P) (ht : Reduces O t T) :
    Reduces O (HL2h p t) (HL2h P T) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  refine ⟨HL2h p0 t0,?_,?_⟩
  · change O.subtype (HL2h p0 t0) = _
    simp only [HL2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,vp,vt]
  · simp only [HL2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,wp,wt]

theorem movHd2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) (he : Reduces O e E) :
    Reduces O (Hd2h p t m e) (Hd2h P T M E) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  obtain ⟨m0,vm,wm⟩ := hm
  change O.subtype m0 = _ at vm
  obtain ⟨e0,ve,we⟩ := he
  change O.subtype e0 = _ at ve
  refine ⟨Hd2h p0 t0 m0 e0,?_,?_⟩
  · change O.subtype (Hd2h p0 t0 m0 e0) = _
    simp only [Hd2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,vp,vt,vm,ve]
  · simp only [Hd2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,wp,wt,wm,we]

theorem movHdd2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) (he : Reduces O e E) :
    Reduces O (Hdd2h p t m e) (Hdd2h P T M E) := by
  obtain ⟨p0,vp,wp⟩ := hp
  change O.subtype p0 = _ at vp
  obtain ⟨t0,vt,wt⟩ := ht
  change O.subtype t0 = _ at vt
  obtain ⟨m0,vm,wm⟩ := hm
  change O.subtype m0 = _ at vm
  obtain ⟨e0,ve,we⟩ := he
  change O.subtype e0 = _ at ve
  refine ⟨Hdd2h p0 t0 m0 e0,?_,?_⟩
  · change O.subtype (Hdd2h p0 t0 m0 e0) = _
    simp only [Hdd2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,vp,vt,vm,ve]
  · simp only [Hdd2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,wp,wt,wm,we]

theorem movobsH2h (hp : Reduces O p P) (ht : Reduces O t T) (hm : Reduces O m M) (he : Reduces O e E) :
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
    simp only [obs2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,vp,vt,vm,ve]
  · simp only [obs2h,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat,wp,wt,wm,we]


end QSR.Integration.Ord.AxisField.Lower
