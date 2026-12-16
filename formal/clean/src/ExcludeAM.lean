import BridgeAM
import MotionAM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAM
open CrossAF QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}

open CrossAJ

theorem exclude {w v₀ t p c q e : ResidueField O} (r : Remaining) (rows : FieldRows h r)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v₀)
    (f : FaceW2 h O co v₀ t p c q e)
    (ind : letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
           AlgebraicIndependent ℂ ![w,v₀])
    (mv : c≠p)
    (nr : 1+(t*v₀)^2/(putConstant co (m.a:ℂ))^2≠0)
    (rel : p+((t*v₀)^2/(putConstant co (m.a:ℂ))^2)*c=0)
    (conic : ((t*v₀)^2/(putConstant co (m.a:ℂ))^2)*(c^2+4*c+2)=2)
    (ce : e= -c*(c+2)) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  obtain ⟨nw,_⟩ := CrossAJ.trans co ind (m.a:ℂ) (m.b:ℂ)
  obtain ⟨u₁,v,ru,hp,eq,nz,nv,du,dv⟩ := motion f mv nr rel conic ce
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nt := f.nt
  have ht := f.speed
  obtain ⟨_,_,hs,_,_⟩ := jets77 h co st g hw hu (Reduces.self (⟨_,g.du⟩ : O))
  have hy : Reduces O (η*y2g h) (-2*(t*v₀)) := by
    unfold y2g
    convert ht.mul hs using 1 <;> ring
  obtain ⟨wd,dw⟩ := wStep co g hw ht nt hy
  have dt : Pair74 h O η 1 t (t*(2+u₁*v)) := by
    convert f.dt using 1
    rw [hp]
    ring
  have dj : Pair74 h O η 1 (2*putConstant co (m.lam:ℂ)) 0 := by
    simpa only [map_ofNat,map_mul] using
      Pair74.cst (h:=h) (η:=η) co (2*(m.lam:ℂ))
  let ss := 2*algebraMap ℂ K (m.a:ℂ)
  let y := ss⁻¹*y2g h
  have ssr : Reduces O ss (2*putConstant co (m.a:ℂ)) := by
    simpa only [map_ofNat,map_mul] using co.specialize (2*(m.a:ℂ))
  have ns := mul_ne_zero two_ne_zero na
  have sn := ssr.nonzero ns
  have my : y∈intrinsic h := mul_mem
    (inv_mem (mul_mem (ofNat_mem _ 2) ((intrinsic h).algebraMap_mem (m.a:ℂ))))
    (mul_mem (pow_mem (intrinsic_jets h 0).1 2) (mem74 h).1)
  have ff := geometry g my (2*(m.lam:ℂ))
  have base : y2g h=ss*y := by unfold y;rw [mul_inv_cancel_left₀ sn]
  have ds : δ ss=0 := by
    rw [show ss=algebraMap ℂ K (2*(m.a:ℂ)) by rw [map_mul,map_ofNat]]
    exact Derivation.map_algebraMap δ _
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
  have u0 : Reduces O (η*y) u₁ := by
    have z := hy.div ssr ns
    rw [y0,← ru,mul_div_cancel_left₀ _ sn,mul_div_cancel_left₀ _ ns] at z
    exact z
  have rp : Reduces O (η^2*δ (x2g h)) (-u₁*v) := by
    rw [← hp]
    convert f.curvature.sub ((g.tiny.pow 2).mul wd) using 1
    · rw [x2g,map_sub,mul_sub]
    · ring
  have nx : X h ≠ 0 := fun hz => g.ne (by rw [hz,inv_zero])
  have x0 : η*x2g h=1-η*W h := by rw [x2g,mul_sub,show η*X h=1 from inv_mul_cancel₀ nx]
  have rP := tinyP2j r rows co st g (as_member hw) (as_member hu) (as_member ht)
  rw [weightP2j,pow_one,x0,y0,y1,y2,y3] at rP
  have rH := tinyH2j r rows co st g (as_member hw) (as_member hu) (as_member ht)
  rw [weightH2j,pow_one,x0,y0,y1,y2,y3] at rH
  have rG := tinyG2j r rows co st g (as_member hw) (as_member hu) (as_member ht)
  rw [weightG2j,pow_one,x0,y0,y1,y2,y3] at rG
  exact bridge co g ff na nt nw eq nz nv du dv dt dw dj
    (co.specialize (m.a:ℂ)) (co.specialize (m.b:ℂ)) (co.specialize (m.lam:ℂ))
    ht hw wd (co.specialize (r.K₀:ℂ)) (co.specialize (r.p₂ 0:ℂ))
    (co.specialize (r.p₂ 1:ℂ)) (co.specialize (r.p₂ 2:ℂ)) u0 rp rP rH rG

end QSR.Integration.Ord.AxisField.Lower.CrossAM
