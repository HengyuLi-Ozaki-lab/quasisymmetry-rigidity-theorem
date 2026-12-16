import CheckSlowW4d
import CenterW4d
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 230000

namespace Drift4d

variable {t x z p A μ ν g T d : K} {O : ValuationSubring K} {σ : ℕ → K}
variable {y u v w : ResidueField O}

theorem trace (c : Base139 O σ) (lim : Limits140 O σ)
    {a b f e : Form65} (ra : Reduces O (a.eval σ) 0)
    (rb : Reduces O (b.eval σ) 0) (rf : Reduces O (f.eval σ) 0)
    (re : Reduces O (e.eval σ) 0) :
    Reduces O ((parts a b f e).eval σ/σ 9) 0 := by
  change Reduces O ((σ 9*a.eval σ+(coreX140.eval σ*b.eval σ+
    (coreV140.eval σ*f.eval σ+coreB140.eval σ*e.eval σ)))/σ 9) 0
  rw [add_div,add_div,add_div,mul_div_cancel_left₀ _ c.ng,
    mul_div_right_comm,mul_div_right_comm (coreV140.eval σ),mul_div_right_comm (coreB140.eval σ)]
  simpa only [mul_zero,zero_add] using ra.add (((Reduces.self (⟨_,lim.1⟩ : O)).mul rb).add
    (((Reduces.self (⟨_,lim.2.1⟩ : O)).mul rf).add ((Reduces.self (⟨_,lim.2.2.1⟩ : O)).mul re)))

theorem slope (co : ConstantsIn O) (c : Base139 O σ) (lim : Limits140 O σ)
    (ra : Reduces O (σ 2) u) (rd : Reduces O (σ 10) y) (rw₁ : Reduces O (σ 11) w) :
    Reduces O (corrP.eval σ/σ 9) (u*y*w) := by
  have e := exact_spec133 c.sq _ matchSlow
  rw [testP,read_sub,read_sub,leadP,read_sub] at e
  have q : Reduces O (partsP.eval σ/σ 9) 0 :=
    trace c lim (noise_zero139 co c _ _ _ _ _ _) (noise_zero139 co c _ _ _ _ _ _)
      (noise_zero139 co c _ _ _ _ _ _) (noise_zero139 co c _ _ _ _ _ _)
  have a : Reduces O (adsWW4a.eval σ) (u*y*w) := (ra.mul rd).mul rw₁
  have b : Reduces O ((coreX140.eval σ+coreV140.eval σ)/σ 9) 0 := lim.2.2.2.2.1
  have eq : corrP.eval σ = partsP.eval σ+(σ 9*adsWW4a.eval σ-
      (coreX140.eval σ+coreV140.eval σ)) := sub_eq_iff_eq_add.mp (sub_eq_zero.mp e)
  rw [eq,add_div,sub_div,mul_div_cancel_left₀ _ c.ng]
  simpa only [sub_zero,zero_add] using q.add (a.sub b)

theorem firstRate (na : A ≠ 0) (nt : t ≠ 0) (sa : Reduces O A 0)
    (sg : Reduces O g (-1)) (sd : Reduces O d y) (ny : y ≠ 0)
    (sp : Reduces O p 0) (rt : Reduces O (T/A) (u*y*w))
    (mm : μ/A^2 ∈ O) (mn : ν/A^2 ∈ O) :
    Reduces O (t*(T-μ-ν)/((1+p)^2*(A*d))/(t*g^2)) (u*w) := by
  have op : Reduces O (1+p) 1 := by simpa using (Reduces.one O).add sp
  have spn := op.nonzero one_ne_zero
  have ng := sg.nonzero (neg_ne_zero.mpr one_ne_zero)
  have nd := sd.nonzero ny
  have small {a : K} (m : a/A^2 ∈ O) : Reduces O (a/A) 0 := by
    apply vanish sa na
    rwa [←div_mul_eq_div_div,←pow_two]
  have s := (rt.sub (small mm)).sub (small mn)
  have v : Reduces O ((1+p)^2*d*g^2) y := by
    simpa using ((op.pow 2).mul sd).mul (sg.pow 2)
  convert s.div v ny using 1
  · field_simp [nt,na,nd,ng,spn]
    ring
  · field_simp [ny]
    ring

end Drift4d
end QSR.Integration.Ord.AxisField.Lower

