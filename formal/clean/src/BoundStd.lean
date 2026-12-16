import EndSta
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat

variable {r : Remaining} {w : ResidueField O} {d : ℝ}
noncomputable def rate (h : Ready u m) := δ (sqU h)-(point h+2)*valY h
noncomputable def combo (h : Ready u m) (b t : ℝ) :=
  (point h-realInclusion t)*rate h-2*realInclusion b*valY h

theorem high (b : At h O w) (eq : sqU h=point h^2+realInclusion d)
    (rt : Reduces O (torque h) (putConstant b.mv.co (StrongRead.torsion m r:ℂ))) :
    point h^2*(drive h-realInclusion (theta m r)) ∈ O := by
  let e := (X h)⁻¹
  let t := StrongRead.torsion m r
  have co := b.mv.co
  have g : Reduces O (torque h-realInclusion t) 0 := by
    have y := rt.sub (co.specialize (t:ℂ))
    rw [show t=StrongRead.torsion m r from rfl,sub_self] at y
    exact y
  have it : torque h-realInclusion t∈intrinsic h :=
    sub_mem (torsion_mem h) ((intrinsic h).algebraMap_mem (t:ℂ))
  have tp := small2 b.mv.toClockW0j it g (by
    rw [map_sub,show δ (realInclusion t)=0 from Derivation.map_algebraMap δ (t:ℂ),sub_zero]
    exact Strong0aa.torque_fit b.mv b.cv b.gn)
  have c := minus (prod (prod (numeral co 4) (regular co m.a)) (pwr (n:=2) (ci h co)))
  rw [shifted,mul_left_comm (point h^2) _ (_-_)]
  apply prod c
  convert prod (pwr (n:=2) (b.growth eq)) tp using 1
  have nx : X h≠0 := fun z => b.mv.ne (by rw [z,inv_zero])
  field_simp <;> ring

theorem capRate {F : Type} [_root_.Field F] [CharZero F]
    (x y w A t b p : F) (nx : x≠0) (sc : A=b*(t+2))
    (op : denom x 0 A*(2*y)=x^2*w*x^2*(x^2+4*x+4-2*p)) :
    base x⁻¹ 0 A*((x-t)*(2*x*y-(x+2)*(x^2*w))-2*b*(x^2*w)) =
      w*(-2*(x^2*(p+b))+2*t*(x*(p+b))+4*A-2*A*t+(4*A*b-4*A*t)*x⁻¹) := by
  unfold denom at op
  unfold base
  rw [sc] at op ⊢
  apply mul_left_cancel₀ (pow_ne_zero 4 nx)
  simp only [inv_pow]
  linear_combination (norm := field_simp <;> ring) (x-t)*x*op

theorem comboAt (rows : FieldRows h r) (ends : EndsW0j h) (co : ConstantsIn O)
    (s : StrongEnd h O) (eq : sqU h=point h^2+realInclusion 0)
    (b t : ℝ) (eb : b= -theta m r) (sc : scaleA m=b*(t+2)) :
    combo h b t∈O := by
  obtain ⟨w,u⟩ := atPole rows ends co s
  have out : point h∉O := fun i => s.1 (at_finite eq co i)
  have nx : point h≠0 := fun z => out (z ▸ O.zero_mem)
  have sx := (small_iff (inv_ne_zero nx)).mpr (by rw [inv_inv];exact out)
  have rt := StrongRead.specialize rows ends co s
  have i1 := as_member (u.diff eq rt).2
  have i2 := high u eq rt
  have e : drive h+realInclusion b=drive h-realInclusion (theta m r) := by
    rw [eb,map_neg,sub_eq_add_neg]
  rw [←e] at i1 i2
  have ra := co.specialize (scaleA m:ℂ)
  have q2 : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using num O 2
  have rz := Reduces.zero O
  have rb : Reduces O (base (point h)⁻¹ 0 (normA h)) 1 := by
    rw [norm_eq]
    have z := (((Reduces.one O).add (q2.mul sx)).add
      (((q2.mul rz).sub (q2.mul ra)).mul (sx.pow 3))).sub ((rz.pow 2).mul (sx.pow 4))
    simpa only [base,zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),mul_zero,add_zero,sub_zero] using z
  have iv := as_member ((Reduces.one O).div rb one_ne_zero)
  rw [one_div] at iv
  have od := ode h eq (Derivation.map_algebraMap δ (0:ℂ))
  rw [relY,eq,map_zero,add_zero] at od
  have q : normA h=realInclusion b*(realInclusion t+2) := by
    rw [norm_eq,sc,map_mul,map_add,map_ofNat]
  have v := capRate _ _ _ _ _ _ _ nx q od
  have iw := as_member u.rw
  have ia : normA h∈O := by rw [norm_eq];exact regular co _
  have it := regular co t
  have ib := regular co b
  have i4 := numeral co 4
  have i := numeral co 2
  have is := as_member sx
  rw [combo,rate,relY,eq,map_zero,add_zero,dsq]
  rw [←inv_mul_cancel_left₀ (rb.nonzero one_ne_zero)
    ((point h-realInclusion t)*(2*point h*δ (point h)-(point h+2)*(point h^2*W h))-
      2*realInclusion b*(point h^2*W h)),v]
  repeat' first | assumption | apply dif | apply sum | apply prod | apply minus

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
