import PivotAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LastAF
open FaceZ





open EqualAD ConstAE SmallAB
variable {co : ConstantsIn O} {r : Remaining} {w x d t : ResidueField O}

noncomputable def ax (h : Ready u m) := X h-2/3*W h
noncomputable def byv (h : Ready u m) := speed h-2/3*W h
noncomputable def cu (h : Ready u m) := (torque h/k h)^2+1

theorem coords (h : Ready u m) :
    ax h ∈ intrinsic h ∧ byv h ∈ intrinsic h ∧ cu h ∈ intrinsic h ∧ (torque h)⁻¹ ∈ intrinsic h := by
  have l : QSR.Integration.Ord.AxisField.L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mY : speed h∈intrinsic h := div_mem (intrinsic_stable h _ (torsion_mem h)) (torsion_mem h)
  have mt : torque h/k h ∈ intrinsic h := div_mem (torsion_mem h) (intrinsic_jets h 0).1
  have f : 2/3*W h∈intrinsic h :=
    mul_mem (div_mem ((intrinsic h).natCast_mem 2) ((intrinsic h).natCast_mem 3))
      (l (first_coords h).2.1)
  exact ⟨sub_mem (l (first_coords h).2.2.2) f,sub_mem mY f,add_mem (pow_mem mt 2) (one_mem _),
    inv_mem (torsion_mem h)⟩

theorem readSmall (sk : Reduces O (k h)⁻¹ 0)
    (h0 : ConstantEnd h r co w x d t (-1)) (p : Outcome m r co w x d (-1) (2/3)) :
    Reduces O (ax h) 0 ∧ Reduces O (byv h) 0 ∧ Reduces O (cu h) 0 ∧ Reduces O (torque h)⁻¹ 0 := by
  have cm := co.specialize (2/3:ℂ)
  have xx := p.hx
  have hz := h0.rel
  simp only [map_neg,map_one] at hz
  have ht : t^2= -1 := by linear_combination -hz
  have rx := h0.rx.sub (cm.mul h0.rw)
  have ry := h0.ry.sub (cm.mul h0.rw)
  rw [←xx,sub_self,map_div₀ (algebraMap ℂ K),map_ofNat,map_ofNat] at rx ry
  have rz := (h0.rt.pow 2).add (Reduces.one O)
  rw [ht,neg_add_cancel] at rz
  have rl := sk.div h0.rt h0.nt
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nt := (div_ne_zero_iff.mp (h0.rt.nonzero h0.nt)).1
  rw [show (k h)⁻¹/(torque h/k h)=(torque h)⁻¹ by field_simp,zero_div] at rl
  exact ⟨rx,ry,rz,rl⟩

variable {ρ : K} {A B' C L ν D E : ResidueField O}
abbrev AxisPivot (h : Ready u m) (O : ValuationSubring K) (ρ : K)
    (A B' C L ν : ResidueField O) :=
  Pivot O h (ax h) (byv h) (cu h) (torque h)⁻¹ ρ A B' C L ν

structure Frame (h : Ready u m) (O : ValuationSubring K) (ρ : K) (w A B' C L ν D E : ResidueField O) : Prop where
  p : AxisPivot h O ρ A B' C L ν
  dA : Reduces O (δ (ax h)/ρ) D
  dB : Reduces O (δ (byv h)/ρ) E
  ha : DiffPair68 (intrinsic h) δ O A (D-ν*A)
  hb : DiffPair68 (intrinsic h) δ O B' (E-ν*B')
  hc : DiffPair68 (intrinsic h) δ O C (2*(A-B')-ν*C)
  hl : DiffPair68 (intrinsic h) δ O L (-(2/3*w)*L-ν*L)

theorem dCu (nt : torque h≠0) (ρ : K) :
    δ (cu h)/ρ = 2*(torque h/k h)^2*(byv h/ρ-ax h/ρ) := by
  have eq := FaceZ.derivative_ratio nt 1 1
  simp only [FaceZ.ratio,Nat.cast_one,pow_one,one_mul] at eq
  unfold cu byv ax
  have h1 : δ 1=0 := by simpa only [map_one] using δ.map_algebraMap (1:ℂ)
  rw [map_add,h1,add_zero,pow_two,Derivation.leibniz,smul_eq_mul,eq]
  simp only [div_eq_mul_inv]
  ring

theorem dL (nt : torque h≠0) (ρ : K) :
    δ ((torque h)⁻¹)/ρ = -speed h*((torque h)⁻¹/ρ) := by
  unfold speed
  rw [Derivation.leibniz_inv,smul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

theorem frame (g : TangentT1 h O) (sk : Reduces O (k h)⁻¹ 0)
    (h0 : ConstantEnd h r co w x d t (-1)) (s : Outcome m r co w x d (-1) (2/3)) :
    ∃ ρ : K, ∃ A B' C L ν D E, Frame h O ρ w A B' C L ν D E := by
  obtain ⟨ma,mb,mc,ml⟩ := coords h
  obtain ⟨sa,sb,sc,sl⟩ := readSmall sk h0 s
  have nt := (div_ne_zero_iff.mp (h0.rt.nonzero h0.nt)).1
  obtain ⟨ρ,A,B',C,L,ν,p⟩ := obtainPivot g (inv_ne_zero nt) ma mb mc ml sa sb sc sl
  obtain ⟨D,rd,ha⟩ := bounded g p.nz ma p.mm p.dn p.dx
  obtain ⟨E,re,hb⟩ := bounded g p.nz mb p.mm p.dn p.dy
  have v := h0.rel
  simp only [map_neg,map_one] at v
  have ht : t^2= -1 := by linear_combination -v
  have rC := ((num O 2).mul (h0.rt.pow 2)).mul (p.dy.sub p.dx)
  rw [Nat.cast_ofNat,Nat.cast_ofNat,←dCu nt,ht,
      show 2*(-1)*(B'-A)=2*(A-B') by ring] at rC
  have rL := h0.ry.neg.mul p.dv
  have hx := s.hx
  rw [map_div₀,map_ofNat,map_ofNat] at hx
  rw [←dL nt,hx] at rL
  exact ⟨ρ,A,B',C,L,ν,D,E,p,rd,re,ha,hb,paired p.nz mc p.mm p.dn p.dz rC,
    paired p.nz ml p.mm p.dn p.dv rL⟩

end LastAF
end QSR.Integration.Ord.AxisField.Lower
