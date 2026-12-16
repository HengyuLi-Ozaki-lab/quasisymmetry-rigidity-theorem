import Terms30

/-! Tangent projection with the four derivative contributions isolated.
The convolution table is copied by MakeTangent30.py from A4. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.Tangent
open QSR.Projection QSR.Projection.Gauged
variable {ι F : Type} [Field F] [CharZero F]
variable (x : Params F ι) (p : Position F ι 2) (s : ι)

noncomputable def t (i : Fin 4) := (solve (frame x) ((completeLayers x).three p)).t i s

noncomputable def U := ((frame x).BX s).2.1
noncomputable def Vx := ((frame x).BX s).2.2 - x.b*x.k s
noncomputable def W := ((frame x).BY s).2.1 + x.a/x.k s
noncomputable def Z := ((frame x).BY s).2.2 + x.a*(x.k s*x.S s)

noncomputable def n0 :=
  let k := x.k s
  let j := x.S s
  let a := x.τ s
  let b := x.b
  (k*p.t 0 s-a*p.h s+U x s+b*p.u 1 s)/k +
  k*j*(a*p.u 0 s+Vx x s+b*p.v 0 s)+
  2*(U x s*p.u 0 s+(Vx x s+b*k)*p.h s)

noncomputable def dn0 := x.D (p.u 0) s/x.k s+x.k s*x.S s*x.D p.h s
noncomputable def n1 :=
  let k := x.k s
  let j := x.S s
  let t := x.τ s
  let a := x.a
  let b := x.b
  let z := Z x s - a*(k*j)
  let w := W x s - a/k
  let v := Vx x s + b*k
  ((k*p.t 1 s-t*p.v 0 s+W x s+2*b*p.u 2 s-2*a*p.u 0 s)/k +
   k*j*(t*p.u 1 s+Z x s+2*b*p.v 1 s-2*a*p.h s)+
   k*(t*p.u 0 s+Vx x s+b*p.v 0 s)+
   2*(U x s*p.u 1 s+v*p.v 0 s)+2*(w*p.u 0 s+z*p.h s)-x.K₀/2)

noncomputable def n2 :=
  let k := x.k s
  let j := x.S s
  let t := x.τ s
  let a := x.a
  let b := x.b
  let z := Z x s - a*(k*j)
  let w := W x s - a/k
  let v := Vx x s + b*k
  ((k*p.t 2 s-t*p.v 1 s-a*p.u 1 s)/k +
   k*j*(t*p.u 2 s-a*p.v 0 s)+
   k*(t*p.u 1 s+Z x s+2*b*p.v 1 s-2*a*p.h s)+
   2*(U x s*p.u 2 s+v*p.v 1 s)+2*(w*p.u 1 s+z*p.v 0 s))

noncomputable def n3 :=
  let k := x.k s
  let z := Z x s - x.a*(k*x.S s)
  let w := W x s - x.a/k
  k*(x.τ s*p.u 2 s-x.a*p.v 0 s)+2*(w*p.u 2 s+z*p.v 1 s)

noncomputable def dn1 :=
  x.D (p.u 1) s/x.k s+x.k s*x.S s*x.D (p.v 0) s+x.k s*x.D p.h s
noncomputable def dn2 :=
  x.D (p.u 2) s/x.k s+x.k s*x.S s*x.D (p.v 1) s+x.k s*x.D (p.v 0) s
noncomputable def dn3 :=
  x.k s*x.D (p.v 1) s

section
variable {A B C : Type*} [AddCommMonoid C] (z : A → B → C) (u : Series A) (v : Series B)
private theorem cc00 : conv z u v 0 0 =
  (z (u 0 0) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc01 : conv z u v 0 1 =
  (z (u 0 0) (v 0 1) + z (u 0 1) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc02 : conv z u v 0 2 =
  (z (u 0 0) (v 0 2) + z (u 0 1) (v 0 1) + z (u 0 2) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc03 : conv z u v 0 3 =
  (z (u 0 0) (v 0 3) + z (u 0 1) (v 0 2) + z (u 0 2) (v 0 1) + z (u 0 3) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc10 : conv z u v 1 0 =
  (z (u 0 0) (v 1 0)) +
  (z (u 1 0) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc11 : conv z u v 1 1 =
  (z (u 0 0) (v 1 1) + z (u 0 1) (v 1 0)) +
  (z (u 1 0) (v 0 1) + z (u 1 1) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc12 : conv z u v 1 2 =
  (z (u 0 0) (v 1 2) + z (u 0 1) (v 1 1) + z (u 0 2) (v 1 0)) +
  (z (u 1 0) (v 0 2) + z (u 1 1) (v 0 1) + z (u 1 2) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc13 : conv z u v 1 3 =
  (z (u 0 0) (v 1 3) + z (u 0 1) (v 1 2) + z (u 0 2) (v 1 1) + z (u 0 3) (v 1 0)) +
  (z (u 1 0) (v 0 3) + z (u 1 1) (v 0 2) + z (u 1 2) (v 0 1) + z (u 1 3) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc20 : conv z u v 2 0 =
  (z (u 0 0) (v 2 0)) +
  (z (u 1 0) (v 1 0)) +
  (z (u 2 0) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc21 : conv z u v 2 1 =
  (z (u 0 0) (v 2 1) + z (u 0 1) (v 2 0)) +
  (z (u 1 0) (v 1 1) + z (u 1 1) (v 1 0)) +
  (z (u 2 0) (v 0 1) + z (u 2 1) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc22 : conv z u v 2 2 =
  (z (u 0 0) (v 2 2) + z (u 0 1) (v 2 1) + z (u 0 2) (v 2 0)) +
  (z (u 1 0) (v 1 2) + z (u 1 1) (v 1 1) + z (u 1 2) (v 1 0)) +
  (z (u 2 0) (v 0 2) + z (u 2 1) (v 0 1) + z (u 2 2) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc23 : conv z u v 2 3 =
  (z (u 0 0) (v 2 3) + z (u 0 1) (v 2 2) + z (u 0 2) (v 2 1) + z (u 0 3) (v 2 0)) +
  (z (u 1 0) (v 1 3) + z (u 1 1) (v 1 2) + z (u 1 2) (v 1 1) + z (u 1 3) (v 1 0)) +
  (z (u 2 0) (v 0 3) + z (u 2 1) (v 0 2) + z (u 2 2) (v 0 1) + z (u 2 3) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc30 : conv z u v 3 0 =
  (z (u 0 0) (v 3 0)) +
  (z (u 1 0) (v 2 0)) +
  (z (u 2 0) (v 1 0)) +
  (z (u 3 0) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc31 : conv z u v 3 1 =
  (z (u 0 0) (v 3 1) + z (u 0 1) (v 3 0)) +
  (z (u 1 0) (v 2 1) + z (u 1 1) (v 2 0)) +
  (z (u 2 0) (v 1 1) + z (u 2 1) (v 1 0)) +
  (z (u 3 0) (v 0 1) + z (u 3 1) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc32 : conv z u v 3 2 =
  (z (u 0 0) (v 3 2) + z (u 0 1) (v 3 1) + z (u 0 2) (v 3 0)) +
  (z (u 1 0) (v 2 2) + z (u 1 1) (v 2 1) + z (u 1 2) (v 2 0)) +
  (z (u 2 0) (v 1 2) + z (u 2 1) (v 1 1) + z (u 2 2) (v 1 0)) +
  (z (u 3 0) (v 0 2) + z (u 3 1) (v 0 1) + z (u 3 2) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
private theorem cc33 : conv z u v 3 3 =
  (z (u 0 0) (v 3 3) + z (u 0 1) (v 3 2) + z (u 0 2) (v 3 1) + z (u 0 3) (v 3 0)) +
  (z (u 1 0) (v 2 3) + z (u 1 1) (v 2 2) + z (u 1 2) (v 2 1) + z (u 1 3) (v 2 0)) +
  (z (u 2 0) (v 1 3) + z (u 2 1) (v 1 2) + z (u 2 2) (v 1 1) + z (u 2 3) (v 1 0)) +
  (z (u 3 0) (v 0 3) + z (u 3 1) (v 0 2) + z (u 3 2) (v 0 1) + z (u 3 3) (v 0 0)) := by
  simp [conv,Finset.sum_range_succ]
end


set_option maxHeartbeats 3500000 in
theorem tangent0 (hk : x.k s ≠ 0) (hz : x.D (fun _ => 0) s = 0) :
    t x p s  0 = -(n0 x p s  + dn0 x p s )/3 := by
  obtain ⟨bx,byc⟩ := magnetic_columns x s hk hz
  change -((completeLayers x).three p).rad 0 s / (↑(3:ℕ):F) = _
  norm_num [completeLayers,completeLower,lower,n0,dn0,U,Vx,W,Z,bx,byc,
    cc00,cc01,cc02,cc03,cc10,cc11,cc12,cc13,cc20,cc21,cc22,cc23,cc30,cc31,cc32,cc33,
    dot,radial,radialTarget,numerator,current,density,term,form,ψ,
    restrict,arc,pos,posVec,atY,vCoeff,jterm,scale,hk,hz,show (3:Fin 4).val=3 from rfl]
  rw [← sub_eq_zero]
  field_simp (config := { maxDischargeDepth := 40 })
  ring!

set_option maxHeartbeats 3500000 in
theorem tangent1 (hk : x.k s ≠ 0) (hz : x.D (fun _ => 0) s = 0) :
    t x p s  1 = -(n1 x p s  + dn1 x p s )/3 := by
  obtain ⟨bx,byc⟩ := magnetic_columns x s hk hz
  change -((completeLayers x).three p).rad 1 s / (↑(3:ℕ):F) = _
  norm_num [completeLayers,completeLower,lower,n1,dn1,U,Vx,W,Z,bx,byc,
    cc00,cc01,cc02,cc03,cc10,cc11,cc12,cc13,cc20,cc21,cc22,cc23,cc30,cc31,cc32,cc33,
    dot,radial,radialTarget,numerator,current,density,term,form,ψ,
    restrict,arc,pos,posVec,atY,vCoeff,jterm,scale,hk,hz,show (3:Fin 4).val=3 from rfl]
  rw [← sub_eq_zero]
  field_simp (config := { maxDischargeDepth := 40 })
  ring!

set_option maxHeartbeats 3500000 in
theorem tangent2 (hk : x.k s ≠ 0) (hz : x.D (fun _ => 0) s = 0) :
    t x p s  2 = -(n2 x p s  + dn2 x p s )/3 := by
  obtain ⟨bx,byc⟩ := magnetic_columns x s hk hz
  change -((completeLayers x).three p).rad 2 s / (↑(3:ℕ):F) = _
  norm_num [completeLayers,completeLower,lower,n2,dn2,U,Vx,W,Z,bx,byc,
    cc00,cc01,cc02,cc03,cc10,cc11,cc12,cc13,cc20,cc21,cc22,cc23,cc30,cc31,cc32,cc33,
    dot,radial,radialTarget,numerator,current,density,term,form,ψ,
    restrict,arc,pos,posVec,atY,vCoeff,jterm,scale,hk,hz,show (3:Fin 4).val=3 from rfl]
  rw [← sub_eq_zero]
  field_simp (config := { maxDischargeDepth := 40 })
  ring!

set_option maxHeartbeats 3500000 in
theorem tangent3 (hk : x.k s ≠ 0) (hz : x.D (fun _ => 0) s = 0) :
    t x p s  3 = -(n3 x p s  + dn3 x p s )/3 := by
  obtain ⟨bx,byc⟩ := magnetic_columns x s hk hz
  change -((completeLayers x).three p).rad 3 s / (↑(3:ℕ):F) = _
  norm_num [completeLayers,completeLower,lower,n3,dn3,U,Vx,W,Z,bx,byc,
    cc00,cc01,cc02,cc03,cc10,cc11,cc12,cc13,cc20,cc21,cc22,cc23,cc30,cc31,cc32,cc33,
    dot,radial,radialTarget,numerator,current,density,term,form,ψ,
    restrict,arc,pos,posVec,atY,vCoeff,jterm,scale,hk,hz,show (3:Fin 4).val=3 from rfl]
  rw [← sub_eq_zero]
  field_simp (config := { maxDischargeDepth := 40 })
  ring!

end QSR.Integration.Ord.AxisField.Third.Tangent
