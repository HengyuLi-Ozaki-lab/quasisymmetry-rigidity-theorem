import PhysicalAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


noncomputable def originX (h : Ready u m) := P h+2
noncomputable def originY (h : Ready u m) := (X h)⁻¹*δ (P h) - 2*originX h
noncomputable def originE (h : Ready u m) (s : ℂ) :=
  algebraMap ℂ K s*((X h)⁻¹*k h^2)*(z2g h s)⁻¹
noncomputable def originA (h : Ready u m) (s : ℂ) := (X h)⁻¹*z2g h s

structure Chart (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop where
  nzA : originA h s≠0
  nzE : originE h s≠0
  redA : Reduces O (originA h s) 0
  redE : Reduces O (originE h s) 0
  redH : Reduces O (shift h s) 0
  redX : Reduces O (originX h) 0
  redY : Reduces O (originY h) 0
  redM : Tiny134 O (originA h s) (eqM2g (P h) (centre h s) (originE h s) ((X h)⁻¹*δ (centre h s)))
  redQ : Tiny134 O (originA h s) (eqQ2g (P h) (centre h s) (originE h s)
    ((X h)⁻¹*δ (P h)) ((X h)⁻¹*δ ((X h)⁻¹*δ (P h))))
  redB : Tiny134 O (originA h s) (eqB2g (P h) (centre h s) (originE h s) ((X h)⁻¹*δ (P h)))
  dE : (X h)⁻¹*δ (originE h s) = (2-centre h s)*originE h s
  dA : (X h)⁻¹*δ (originA h s) = (centre h s - 2*P h)*originA h s

theorem chart (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n=0) : Chart h O s := by
  letI : CharZero (ResidueField O) := co.characteristic
  have ns : putConstant co s≠0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have bn := (in_family g data hp hq).1
  have hb : b=0 := by rw [bn,hn,mul_zero]
  have xr : Reduces O (originX h) 0 := by
    have a := face.curvature.add (CubicI.num O 2)
    rw [hp] at a
    convert a using 1 <;> norm_num
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := low (first_coords h).2.2.2
  have mp : P h∈intrinsic h :=
    mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ mx)
  have vv : Reduces O ((X h)⁻¹*δ (P h)) 0 := by
    have t := replace2g g face.dp mp (by rw [one_mul];exact face.curvature)
    rw [one_mul,hq] at t
    exact t
  have hx : (X h)⁻¹*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ (X h)⁻¹= -P h := by
    rw [Derivation.leibniz_inv,smul_eq_mul]
    unfold P
    ring
  have E : Reduces O (originE h s) 0 := by rw [←hb];exact data.factor
  have N : Reduces O (centre h s) 0 := by rw [←hn];exact data.rate
  obtain ⟨a,d,f⟩ := physical r rows st g hw hu face dq data pole hp hq hn
  refine ⟨mul_ne_zero g.ne data.nonzero,mul_ne_zero (mul_ne_zero ((co.specialize s).nonzero ns)
    (face.speed.nonzero face.nt)) (inv_ne_zero data.nonzero),data.small,E,?_,xr,?_,a,d,f,?_,?_⟩
  · convert E.sub ((CubicI.num O 4).mul N) using 1 <;> norm_num
  · convert vv.sub ((CubicI.num O 2).mul xr) using 1 <;> norm_num
  · exact dscale _ (z2g h s) (P h) (centre h s) s hx rfl de
  · have zz := (Force2aa.coordinates (X h)⁻¹ (X h) (z2g h s) (P h) (centre h s)
      data.nonzero rfl rfl de).2.2.1
    unfold originA
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,de]
    linear_combination (X h)⁻¹*zz

end QSR.Integration.Ord.AxisField.Lower.OriginAG
