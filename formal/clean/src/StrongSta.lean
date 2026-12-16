import GlobalSta
import LimitSta
import CommonStb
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

variable {r : Remaining} {w : ResidueField O} {d : ℝ}

noncomputable def scaleA (m : Mark Ω B Ψ) : ℝ :=
  4*m.a^2/(m.a*m.b)^3

noncomputable def theta (m : Mark Ω B Ψ) (r : Remaining) : ℝ :=
  2*m.a*(m.lam-2*StrongRead.torsion m r)/(m.a*m.b)^2

theorem norm_eq (h : Ready u m) : normA h=realInclusion (scaleA m) := by
  simp only [scaleA,map_div₀,map_mul,map_pow,map_ofNat]
  rfl

theorem shifted (h : Ready u m) (r : Remaining) :
    drive h-realInclusion (theta m r)=
    -(4*realInclusion m.a*(q68 h)⁻¹^2)*(torque h-realInclusion (StrongRead.torsion m r)) := by
  unfold drive theta
  simp only [map_div₀,map_pow,map_mul,map_sub,map_ofNat,
    show realInclusion m.a*realInclusion m.b=q68 h from rfl]
  simp only [div_eq_mul_inv,inv_pow]
  ring

theorem At.growth (b : At h O w) (eq : sqU h=point h^2+realInclusion d) :
    (X h)⁻¹*point h ∈ O := by
  let e := (X h)⁻¹
  have co := b.mv.co
  obtain ⟨_,_,rb⟩ := Strong0aa.leading b.mv b.gn
  have me : e∈O := as_member b.mv.te
  have nb : e^2*U₀ h∈O := by
    have p : e^2*U₀ h=e^2*Strong0aa.bend h-4 := by
      rw [Strong0aa.bend,mul_add, mul_left_comm (e^2) 4,←mul_pow e (X h),show e*X h=1 from b.mv.one]
      unfold U₀
      ring
    rw [p]
    exact dif (prod (pwr me) (as_member rb)) (numeral co 4)
  apply square
  rw [mul_pow,show point h^2=sqU h-realInclusion d from by rw [eq,add_sub_cancel_right]]
  change e^2*(sqU h-realInclusion d)∈O
  rw [mul_sub,sqU,div_eq_mul_inv,←mul_assoc,mul_left_comm _ 2]
  exact dif (prod (prod (numeral co 2) nb) (ci h co)) (prod (pwr me) (regular co d))

theorem At.diff (b : At h O w) (eq : sqU h=point h^2+realInclusion d)
    (rt : Reduces O (torque h) (putConstant b.mv.co (StrongRead.torsion m r:ℂ))) :
    Reduces O (drive h-realInclusion (theta m r)) 0 ∧
    Reduces O (point h*(drive h-realInclusion (theta m r))) 0 := by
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
  have tx : Reduces O (point h*(torque h-realInclusion t)) 0 := by
    convert smulW1f b.mv.te (prod (b.growth eq) tp) using 1
    have nx : X h≠0 := fun z => b.mv.ne (by rw [z,inv_zero])
    field_simp
    <;> ring
  have c := minus (prod (prod (numeral co 4) (regular co m.a)) (pwr (n:=2) (ci h co)))
  rw [shifted,mul_left_comm (point h) _ (_-_)]
  constructor
  · rw [mul_comm]
    exact smulW1f g c
  · rw [mul_comm]
    exact smulW1f tx c

noncomputable def solve (h : Ready u m) (b : ℝ) :=
  corrected (point h) (δ (point h)) (valY h) (realInclusion b)

theorem receive (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (s : StrongEnd h O) (eq : sqU h=point h^2+realInclusion d)
    (b : ℝ) (eb : b=d-theta m r) :
    ∃ w, 2*w^2+putConstant co ((m.a:ℂ)*(m.b:ℂ))=0 ∧
      Reduces O (solve h b) (w*putConstant co ((2*(scaleA m+d-b^2-2*b):ℝ):ℂ)) := by
  obtain ⟨w,u⟩ := atPole rows ends co s
  have out : point h∉O := fun i => s.1 (at_finite eq co i)
  have nx : point h≠0 := fun z => out (z ▸ O.zero_mem)
  have sx := (small_iff (inv_ne_zero nx)).mpr (by rw [inv_inv];exact out)
  obtain ⟨rp,rt⟩ := u.diff eq (StrongRead.specialize rows ends co s)
  have pp := rp.add (co.specialize (theta m r:ℂ))
  change Reduces O (_-realInclusion (theta m r)+realInclusion (theta m r)) _ at pp
  rw [sub_add_cancel,zero_add] at pp
  have e : theta m r=d-b := by linear_combination eb
  rw [e,map_sub] at rt
  rw [e] at pp
  refine ⟨w,u.sq,?_⟩
  have od := ode h eq (Derivation.map_algebraMap δ (d:ℂ))
  rw [norm_eq,relY,eq] at od
  rw [solve,relY,eq]
  exact cap_at co sx nx u.rw d (scaleA m) b rfl pp rt od

end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
