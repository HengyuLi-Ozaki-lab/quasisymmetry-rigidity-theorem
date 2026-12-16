import BridgeAJ
import BasisAJ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAJ
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem exclude {w v t p c q e Q : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (f : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v])
    (hp : p=0) (hq : q=0)
    (sq : (t*v)^2=(putConstant co (m.a:ℂ))^2) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  obtain ⟨nw,tw⟩ := trans co ind (m.a:ℂ) (m.b:ℂ)
  obtain ⟨s,j,rs,sa,sj,jl⟩ := sign co (m.a:ℂ) (m.lam:ℂ) sq
  have ns : putConstant co s≠0 := by
    rw [rs]
    exact mul_ne_zero (by norm_num) (mul_ne_zero f.nt f.nv)
  have sa₀ := congrArg (putConstant co) sa
  have sj₀ := congrArg (putConstant co) sj
  have jl₀ := congrArg (putConstant co) jl
  have sa₁ := congrArg (algebraMap ℂ K) sa
  have sj₁ := congrArg (algebraMap ℂ K) sj
  simp only [map_sub,map_mul,map_pow,map_ofNat,map_zero] at sa₀ sj₀ jl₀ sa₁ sj₁
  have eq := dq.zero g hq
  have jets := jet2g g st hw hu f dq s rs
  rw [hp,hq,eq] at jets
  norm_num at jets
  obtain ⟨z0,z1,z2,z3⟩ := readY co rfl jets
  obtain ⟨wd,dw⟩ := wStep co g hw f.speed f.nt z0
  have dt : Pair74 h O η 1 t (2*t) := by
    convert f.dt using 1
    rw [hp]
    ring
  let ss := algebraMap ℂ K s
  let y := ss⁻¹*y2g h
  have hs : Reduces O ss (putConstant co s) := co.specialize s
  have sn := hs.nonzero ns
  have my : y∈intrinsic h := mul_mem (inv_mem ((intrinsic h).algebraMap_mem s))
    (mul_mem (pow_mem (intrinsic_jets h 0).1 2) (mem74 h).1)
  have ff := geometry g my j
  have base : y2g h=ss*y := by unfold y;rw [mul_inv_cancel_left₀ sn]
  have ds : δ ss=0 := Derivation.map_algebraMap δ s
  have y0 : η*y2g h=ss*(η*y) := by rw [base];ring
  have y1 : η^2*δ (y2g h)=ss*(η^2*δ y) := by
    rw [base,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ds]
    ring
  have y2 : η^3*δ (δ (y2g h))=ss*(η^3*δ (δ y)) := by
    rw [base]
    simp only [Derivation.leibniz,smul_eq_mul,ds,mul_zero,add_zero]
    ring
  have y3 : η^4*δ (δ (δ (y2g h)))=ss*(η^4*δ (δ (δ y))) := by
    rw [base]
    simp only [Derivation.leibniz,smul_eq_mul,ds,mul_zero,add_zero]
    ring
  have under {x b : K} {z : ResidueField O} (rb : Reduces O b z) (eb : b=ss*x) :
      Reduces O x (z/putConstant co s) := by
    have o := rb.div hs ns
    rw [eb,mul_div_cancel_left₀ _ sn] at o
    exact o
  have u0 := under z0 y0
  have u1 := under z1 y1
  have u2 := under z2 y2
  have u3 := under z3 y3
  rw [div_self ns] at u0
  rw [zero_div] at u1 u2 u3
  have nx : X h ≠ 0 := fun hz => g.ne (by rw [hz,inv_zero])
  have x0 : η*x2g h=1-η*W h := by rw [x2g,mul_sub,show η*X h=1 from inv_mul_cancel₀ nx]
  have ht := f.speed
  have rP := tinyP2j r rows co st g (as_member hw) (as_member hu) (as_member ht)
  rw [weightP2j,pow_one,x0,y0,y1,y2,y3] at rP
  have rH := tinyH2j r rows co st g (as_member hw) (as_member hu) (as_member ht)
  rw [weightH2j,pow_one,x0,y0,y1,y2,y3] at rH
  have rG := tinyG2j r rows co st g (as_member hw) (as_member hu) (as_member ht)
  rw [weightG2j,pow_one,x0,y0,y1,y2,y3] at rG
  exact bridge co g ff sa₁ sj₁ sa₀ sj₀ jl₀ ns f.nt nw tw
    (Pair74.cst co (m.a:ℂ)) (Pair74.cst co (m.b:ℂ))
    (Pair74.cst co s) (Pair74.cst co j) dw dt
    (co.specialize (m.a:ℂ)) (co.specialize (m.b:ℂ)) (co.specialize (m.lam:ℂ))
    hs ht hw (co.specialize j) wd
    (co.specialize (r.K₀:ℂ)) (co.specialize (r.p₂ 0:ℂ))
    (co.specialize (r.p₂ 1:ℂ)) (co.specialize (r.p₂ 2:ℂ)) u0 u1 jets.u1 jets.u2 jets.u3 u2 u3 rP rH rG

end QSR.Integration.Ord.AxisField.Lower.CrossAJ
