import ReadTe
import GrowthTe
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {w x t : ℂ}


open FastGe FastGf
variable {r : Remaining}

open FastGe.Up

variable {ρ E ξ : ℂ}

theorem Site.packFirst (a : Site h r O w x t ρ E ξ)
    (fst : orderOne h O (X h-c x) ∧ orderOne h O (torque h/k h-c t))
    (g : Position h O w x t) (k0 : g.p.M=k h) :
    RegTe h O w x t (-2*(m.a:ℂ)*t/((2-ρ)*w)) g.U g.T := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mt := div_mem (torsion_mem h) mk
  have sm : Reduces O (k h)⁻¹ 0 := (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact a.st.base.out)
  have pick {f : K} {j v : ℂ} (mf : f∈intrinsic h) (ord : orderOne h O (f-c j))
      (eq : g.p.Jet f j v) : Reduces O (k h*(f-c j)) (putConstant a.co v) := by
    obtain ⟨u,rd⟩ := FastGi.residue_lift a.st.base (mul_mem mk
      (sub_mem mf ((intrinsic h).algebraMap_mem j))) (inv_mem mk) (inv_ne_zero nk) sm ord
    have e := eq.value
    rw [k0,project_value g.p.Λ rd] at e
    rw [←e]
    exact rd
  refine ⟨a.tangent,a.sq,?_,a.shear,pick mx fst.1 g.vx,pick mt fst.2 g.vt⟩
  rw [a.scale]
  have d := a.nr
  have e := a.nw
  field_simp
  ring

theorem twoValues (s : Two h r O w x t) (rows : FieldRows h r) :
    ∃ U V₀, RegTe h O w x t (-2*(m.a:ℂ)*t/((2-(2/3))*w)) U V₀ ∧
      t*U*w/(m.a:ℂ)=((-(91*(tbB m r)+28*(m.b*m.lam)-356)/504:ℝ):ℂ) ∧ V₀*w^2/(m.a:ℂ)=((-(35*(tbB m r)+28*(m.b*m.lam)-76)/112:ℝ):ℂ) := by
  have mt := as_member s.st.rt
  obtain ⟨g,e,z,v,k0⟩ := s.tangent.full s.shear s.scale (two_labels s rows).2
  have ok := fixTwounit s g e v z
  have R := readTwoUnitR r g s.nw ok s.e (rowR_small r rows s.st.base mt)
  have H := readTwoUnitH r g s.nw ok s.e (rowH_small r rows s.st.base mt)
  have G := readTwoUnitG r g s.nw ok s.e (rowG_small r rows s.st.base mt)
  have u0 : cu g=-(91*(cb m r w)+28*(cl m w)-356)/504 := by
    linear_combination (252*(cb m r w)-322*(cl m w)-2881)*R/4536+(9*(cb m r w)+7*(cl m w)-72)*H/648+G/1728
  have v0 : cv g=-(35*(cb m r w)+28*(cl m w)-76)/112 := by
    linear_combination -(252*(cb m r w)-322*(cl m w)-2719)*R/1008-(9*(cb m r w)+7*(cl m w)-72)*H/144-G/384
  rw [s.extra.1,s.norms.2.2.2] at u0 v0
  refine ⟨g.U,g.T,s.packFirst (twoFirst s rows) g k0,?_,?_⟩
  · push_cast;exact u0
  · push_cast;exact v0

theorem sevenValues (s : Seven h r O w x t) (rows : FieldRows h r) :
    ∃ U V₀, RegTe h O w x t (-2*(m.a:ℂ)*t/((2-(7/16))*w)) U V₀ ∧
      t*U*w/(m.a:ℂ)=((-(1027091*(tbB m r)-147600*(m.b*m.lam)+1737884)/58791950:ℝ):ℂ) ∧ V₀*w^2/(m.a:ℂ)=(((2606288*(tbB m r)-8141575*(m.b*m.lam)-3386464)/58791950:ℝ):ℂ) := by
  have mt := as_member s.st.rt
  obtain ⟨g,e,z,v,k0⟩ := s.tangent.full s.shear s.scale (seven_labels s rows).2
  have ok := fixSevenunit s g e v z
  have R := readSevenUnitR r g s.nw ok s.e (rowR_small r rows s.st.base mt)
  have H := readSevenUnitH r g s.nw ok s.e (rowH_small r rows s.st.base mt)
  have G := readSevenUnitG r g s.nw ok s.e (rowG_small r rows s.st.base mt)
  have u0 : cu g=-(1027091*(cb m r w)-147600*(cl m w)+1737884)/58791950 := by
    linear_combination -(6888*(cb m r w)-5945*(cl m w)-718038)*R/7055034-(128*(cb m r w)-41*(cl m w)-144)*H/344148+128*G/258111
  have v0 : cv g=(2606288*(cb m r w)-8141575*(cl m w)-3386464)/58791950 := by
    linear_combination -8*(20664*(cb m r w)-17835*(cl m w)-318658)*R/1175839-12*(128*(cb m r w)-41*(cl m w)-144)*H/28679+2048*G/28679
  rw [s.extra.1,s.norms.2.2.2] at u0 v0
  refine ⟨g.U,g.T,s.packFirst (sevenFirst s rows) g k0,?_,?_⟩
  · push_cast;exact u0
  · push_cast;exact v0

end QSR.Integration.Ord.AxisField.Lower.FastTc
