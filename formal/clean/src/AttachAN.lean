import SingleAN
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SingleAN
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]


open First2y
open ChangeI

def Reduced (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O)
    (s : ℂ) (n w t : ResidueField O) : Prop :=
  (OneC h O co s n w t ↔ ScalarC h O co s n w t) ∧
  ∃ z : ResidueField O,
    Reduces O (First2x.shift h s/(X h)⁻¹) z ∧
    Pair74 h O (X h)⁻¹ 1 (invariant z n t w (putConstant co s/t^2)) 0 ∧
    (OneC h O co s n w t →
      n=2 ∧ invariant z n t w (putConstant co s/t^2)=1 ∧
      Reduces O (First2x.shift h s/First2x.amp h s)
        (1024*putConstant co (-s/4)/t^3+16-64*w/t) ∧ ¬ ThirdN h O co s w t)

theorem amplitude [CharZero F] {z t w S : F} (nt : t≠0) (nw : w≠0)
    (j : invariant z 2 t w (S/t^2)=1) :
    4*2*z/t = 1024*(-S/4)/t^3+16-64*w/t := by
  unfold invariant at j
  rw [div_eq_iff (mul_ne_zero (by norm_num) nw)] at j
  have eq : z=2*t-8*w-32*(S/t^2) := by linear_combination j
  rw [eq]
  field_simp
  <;> ring

theorem reduce (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M) (pole : z2g h s ∉ O ↔ b=0)
    (hp : p= -2) (hq : q=0) (hn : n≠0) (nw : w≠0)
    (ord : TestAL.FirstOrder h O co s r n t w) : Reduced h O co s n w t := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  let z₀ := z2g h s
  let E := algebraMap ℂ K s*(η*k h^2)*z₀⁻¹
  let N := centre h s
  let d := First2x.shift h s
  have mz := (jet2g g st hw hu face dq s data.sign).zmem
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := low (first_coords h).2.2.2
  have mp : P h∈intrinsic h :=
    mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ mx)
  have mn : N∈intrinsic h :=
    add_mem mp (mul_mem (mul_mem (inv_mem mz) g.inside) (intrinsic_stable h _ mz))
  have me : E∈intrinsic h :=
    mul_mem (mul_mem ((intrinsic h).algebraMap_mem s) (mul_mem g.inside
      (pow_mem (intrinsic_jets h 0).1 2))) (inv_mem mz)
  have md : d∈intrinsic h := sub_mem me (mul_mem (ofNat_mem _ 4) mn)
  obtain ⟨_,na,_,_,dw,dt⟩ := coordinates r st g hw hu face dq data pole hp hq hn
  obtain ⟨bn,mn',_⟩ := in_family g data hp hq
  obtain ⟨ξ,_,hz,_,_,hd⟩ := ord
  have dn := data.dn
  rw [mn'] at dn
  let z := 4*n^2*ξ
  have dz : Pair74 h O η 1 z ((2-n)*z-mu n t w (putConstant co s/t^2)) :=
    ⟨d/η,div_mem md g.inside,by rw [one_mul];exact hz,by rw [one_mul];exact hd⟩
  have dj := constant hn nw dn dt dw (lrate dt face.nt s co) dz
  have eq := equiv_one g face data bn hp hn nw hz
  refine ⟨eq,z,hz,dj,?_⟩
  intro oc
  obtain ⟨ζ,rζ,key⟩ := eq.mp oc
  rw [rζ.unique hz] at key
  obtain ⟨two,one⟩ := collapse co g hn dn dj key
  refine ⟨two,one,?_⟩
  have rl := amp_ratio g face data bn hz
  rw [two] at one
  change Reduces O _ (4*n*z/t) at rl
  rw [two] at rl
  have hdL : Reduces O (First2x.shift h s/First2x.amp h s)
      (1024*putConstant co (-s/4)/t^3+16-64*w/t) := by
    rw [map_div₀,map_neg,map_ofNat,←amplitude face.nt nw one]
    exact rl
  refine ⟨hdL,?_⟩
  subst n
  obtain ⟨ru,_,f,mc,_⟩ := changes g face data hp bn
  have nN : ampN h s≠0 := by rw [f];exact mul_ne_zero na (ru.nonzero one_ne_zero)
  intro j
  obtain ⟨c₁,c₂,Y,d₁,d₂,rd,jet⟩ := thirdN face.nt nw nN j
  obtain ⟨y,ry,obs⟩ := take_Y co s face.nt ru f rd mc jet
  have coef := Force2aa.actual r rows st g hw hu face dq data pole hp hq rfl
  have p0 := face.curvature
  rw [hp] at p0
  exact no_jet g co s face.nt dt dw mz data.nonzero na p0 data.rate hdL coef d₁ d₂ ry obs

end QSR.Integration.Ord.AxisField.Lower.SingleAN
