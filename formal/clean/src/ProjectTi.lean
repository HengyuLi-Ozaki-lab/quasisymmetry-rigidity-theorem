import DefsTi
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ReadingTi
open QSR.Target QSR.LocalJet Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 70000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s α : K} {D : Derivation ℂ K K} {q ν b c : ℂ}
open FastGe Normal0as
variable {z x : K}

theorem clock_ne (g : Clock (intrinsic h) O s D) : s≠0 := by
  intro e
  have p := g.ds
  rw [e,map_zero] at p
  exact zero_ne_one p

theorem read_const (co : ConstantsIn O) (t : ℂ) : Reduces O (FastGe.c t) (putConstant co t) :=
  Reduces.self (⟨_,co t⟩:O)

theorem no_image (g : Clock (intrinsic h) O s D)
    (mz : z∈intrinsic h) (nz : z≠0) (rz : Reduces O (s*D z/z) (putConstant g.co ν))
    (mx : x∈intrinsic h) (bad : Reduces O ((z-(s*D x-FastGe.c ν*x))/z) 0) : False := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have e : Reduces O (s*D z/z-FastGe.c ν) 0 := by
    simpa only [sub_self] using rz.sub (read_const g.co ν)
  have q : Reduces O ((s*D x-FastGe.c ν*x)/z) 1 := by
    convert (Reduces.one O).sub bad using 1
    · field_simp
    · ring
  by_cases a : x/z∈O
  · have v := g.still _ (div_mem mx mz) a
    have p := saddW1f v (smulW1f e a)
    apply one_ne_zero (q.unique _)
    convert p using 1
    rw [div_eq_mul_inv x z,Derivation.leibniz,Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    field_simp
    ring
  have nx : x≠0 := by intro h;rw [h,zero_div] at a;exact a O.zero_mem
  have v : Reduces O (z/x) 0 := (small_iff (div_ne_zero nz nx)).mpr (by rwa [inv_div])
  have y := v.mul q
  rw [zero_mul] at y
  have w : Reduces O (s*D (z/x)/(z/x)) 0 := by
    convert (e.sub y) using 1
    · rw [div_eq_mul_inv z x,Derivation.leibniz,Derivation.leibniz_inv]
      simp only [smul_eq_mul]
      field_simp
      ring
    · ring
  exact nonzeroIW1i (g.strict _ (div_mem mz mx) (div_ne_zero nz nx) v 0 w) rfl

noncomputable def discardedTi (h : Ready u m) (s z : K) (D : Derivation ℂ K K)
    (ν : ℂ) (co : ConstantsIn O) : Submodule ℂ K where
  carrier := {x | ∃ v∈intrinsic h, Reduces O ((x-(s*D v-FastGe.c ν*v))/z) 0}
  zero_mem' := ⟨0,zero_mem _,by simp only [map_zero,mul_zero,sub_self,zero_div];exact Reduces.zero O⟩
  add_mem' := by
    rintro x y ⟨a,ma,ra⟩ ⟨b,mb,rb⟩
    refine ⟨a+b,add_mem ma mb,?_⟩
    convert saddW1f ra rb using 1
    rw [map_add];ring
  smul_mem' := by
    rintro l x ⟨a,ma,ra⟩
    have mb : l • a∈intrinsic h := by
      rw [Algebra.smul_def]
      exact mul_mem ((intrinsic h).algebraMap_mem l) ma
    refine ⟨l • a,mb,?_⟩
    convert smulW1f ra (co l) using 1
    rw [Derivation.map_smul,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def]
    ring

structure LinearRead (h : Ready u m) (O : ValuationSubring K) (s z : K)
    (D : Derivation ℂ K K) (ν : ℂ) where
  read : K →ₗ[ℂ] ℂ
  norm : read z=1
  tiny : ∀ {x}, Reduces O (x/z) 0 → read x=0
  kill : ∀ {x}, x∈intrinsic h → read (s*D x)=ν*read x

theorem extract (g : Clock (intrinsic h) O s D)
    (mz : z∈intrinsic h) (nz : z≠0) (rz : Reduces O (s*D z/z) (putConstant g.co ν)) :
    Nonempty (LinearRead h O s z D ν) := by
  let M := discardedTi h s z D ν g.co
  have no : z∉M := by
    rintro ⟨x,mx,rx⟩
    exact no_image g mz nz rz mx rx
  obtain ⟨f,nf,ker⟩ := Submodule.exists_dual_map_eq_bot_of_nmem no inferInstance
  let F := (f z)⁻¹ • f
  have zero (x : K) (mx : x∈M) : F x=0 := by
    have z0 : f x ∈ M.map f := ⟨x,mx,rfl⟩
    rw [ker,Submodule.mem_bot] at z0
    exact (show (f z)⁻¹ • f x=0 by rw [z0,smul_zero])
  refine ⟨F,show (f z)⁻¹ * f z=1 from inv_mul_cancel₀ nf,?_,?_⟩
  · intro x rx
    exact zero x ⟨0,zero_mem _,by simpa only [map_zero,mul_zero,sub_self,sub_zero]⟩
  · intro x mx
    have e := zero (s*D x-FastGe.c ν*x) ⟨x,mx,by rw [sub_self,zero_div];exact Reduces.zero O⟩
    rw [map_sub,sub_eq_zero] at e
    rw [e]
    change F (algebraMap ℂ K ν*x)=ν*F x
    rw [←Algebra.smul_def,map_smul,smul_eq_mul]

end QSR.Integration.Ord.AxisField.Lower.ReadingTi
