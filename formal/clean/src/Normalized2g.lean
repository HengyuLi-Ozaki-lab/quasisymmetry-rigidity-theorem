import Station2g
import Rates2g
import RowsG2g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 65000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {p q Q d g i l t v c w e : ResidueField O}

theorem prolong2g (co : ConstantsIn O) (a : Tangent69 h O η) {m b M : ResidueField O}
    (dp : Pair74 h O η 1 p q) (dq : Pair74 h O η 1 q Q)
    (dm : Pair74 h O η 1 m M) (db : Pair74 h O η 1 b (b*(2-m)))
    (dg : Pair74 h O η 1 g (i-(p+m)*g))
    (hp : 4*g-b*p+8*m*p-8*m+4*q=0) :
    4*(i-(p+m)*g)-(b*(2-m)*p+b*q)+8*(M*p+m*q)-8*M+4*Q=0 := by
  have r := ((((dg.num 4).add (negPair74 (db.times dp))).add ((dm.times dp).num 8)).add
    (negPair74 (dm.num 8))).add (dq.num 4)
  simp only [Nat.cast_ofNat] at r
  have eq := r.zero a (by linear_combination hp)
  linear_combination eq

structure Null2g (h : Ready u m) (O : ValuationSubring K) (co : ConstantsIn O)
    (s : ℂ) (v t p q Q n b M : ResidueField O) : Prop where
  sq : s^2 = -4*(m.a:ℂ)^2
  sign : putConstant co s = -2*(t*v)
  small : Reduces O ((X h)⁻¹*z2g h s) 0
  nonzero : z2g h s ≠ 0
  regular : (z2g h s)⁻¹ ∈ O
  rate : Reduces O ((X h)⁻¹^2*δ (X h)+(z2g h s)⁻¹*(X h)⁻¹*δ (z2g h s)) n
  factor : Reduces O (algebraMap ℂ K s*((X h)⁻¹*k h^2)*(z2g h s)⁻¹) b
  dn : Pair74 h O (X h)⁻¹ 1 n M
  db : Pair74 h O (X h)⁻¹ 1 b (b*(2-n))
  md : eqM2g p n b M=0
  flow : eqQ2g p n b q Q=0
  obs : eqB2g p n b q=0
  fixed : q=0 → (p= -2 ∧ b=4*n ∧ M=(2-n)*n) ∨ ((p=0 ∨ p= -1) ∧ n=2 ∧ b=8)

theorem normalized2g (r : Remaining) (rows : FieldRows h r) (st : Reduces O (k h)⁻¹ 0)
    (a : Tangent69 h O (X h)⁻¹) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (eq : c=p) (null : (putConstant co (m.a:ℂ))^2+(t*v)^2=0) :
    ∃ s n b M, Null2g h O co s v t p q Q n b M := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨s,sq,sg⟩ := sign2g (m.a:ℂ) null
  have ss : (putConstant co s)^2 = -4*(putConstant co (m.a:ℂ))^2 := by
    rw [← map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ns : putConstant co s ≠ 0 := by
    rw [sg]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have jet := jet2g a st hw hu face dq s sg
  obtain ⟨nz,mem⟩ := nonsmall2g r rows st a hw hu face sq sg jet
  obtain ⟨l,d,g,i,hl,hz,h1,h2,h3,dl,dd,dg⟩ := rates2g a face.curvature jet.zmem nz mem
  obtain ⟨hp,hh⟩ := scale2g r rows co st a hw hu face.speed sq jet hl hz h1 h2 h3
  have hg := scaleG2g r rows co st a hw hu face.speed sq jet hl hz h1 h2 h3
  let n := p+d
  let b := putConstant co s*t*l
  let M := q+(g-(p+d)*d)
  have dn : Pair74 h O (X h)⁻¹ 1 n M := face.dp.add dd
  have db : Pair74 h O (X h)⁻¹ 1 b (b*(2-n)) := by
    convert ((Pair74.cst co s).times face.dt).times dl using 1
    unfold n b
    ring
  have hP := flowP2g ss ns hp (show n=p+d from rfl) (show b=putConstant co s*t*l from rfl)
  have hH := flowH2g ss na ns hP hh rfl rfl
  have md : eqM2g p n b M=0 := by
    unfold eqM2g M n
    unfold n at hP
    linear_combination hP
  have dg' : Pair74 h O (X h)⁻¹ 1 g (i-(p+n)*g) := by
    convert dg using 1
    unfold n
    ring
  have hQ := flowQ2g hP hH md (prolong2g co a face.dp dq dn db dg' hP)
  have hB := flowG2g ss na ns hP hH hg rfl rfl hQ
  have np : p≠2 := eq ▸ face.moving
  exact ⟨s,n,b,M,sq,sg,jet.z0,nz,mem,face.curvature.add h1,((co.specialize s).mul face.speed).mul hl,
    dn,db,md,hQ,hB,fixed_null2g co a face.dp dq dn db np md hQ hB⟩

end QSR.Integration.Ord.AxisField.Lower
