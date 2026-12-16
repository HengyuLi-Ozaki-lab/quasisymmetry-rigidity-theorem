import LeadQ

noncomputable section
namespace QSR.Integration.Ord.Lead
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged

variable {ι : Type*}

def cubic (x : Params ℝ ι) (p : Position ℝ ι 2) (s : ι) (i : Fin 4) :=
  -((completeLayers x).three p).rad i s / (↑(3:ℕ):ℝ)

def n1 (x : Params ℝ ι) (p : Position ℝ ι 2) (s : ι) :=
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

def n2 (x : Params ℝ ι) (p : Position ℝ ι 2) (s : ι) :=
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

def n3 (x : Params ℝ ι) (p : Position ℝ ι 2) (s : ι) :=
  let k := x.k s
  let z := Z x s - x.a*(k*x.S s)
  let w := W x s - x.a/k
  k*(x.τ s*p.u 2 s-x.a*p.v 0 s)+2*(w*p.u 2 s+z*p.v 1 s)

def dn1 (x : Params ℝ ι) (p : Position ℝ ι 2) (s : ι) :=
  x.D (p.u 1) s/x.k s+x.k s*x.S s*x.D (p.v 0) s+x.k s*x.D p.h s
def dn2 (x : Params ℝ ι) (p : Position ℝ ι 2) (s : ι) :=
  x.D (p.u 2) s/x.k s+x.k s*x.S s*x.D (p.v 1) s+x.k s*x.D (p.v 0) s
def dn3 (x : Params ℝ ι) (p : Position ℝ ι 2) (s : ι) :=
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

set_option maxHeartbeats 1800000 in
theorem projection1 (x : Params ℝ ι) (p : Position ℝ ι 2) (s : ι) (hk : x.k s ≠ 0) (hz : x.D (fun _ => 0) s = 0) :
    cubic x p s 1 = -(n1 x p s + dn1 x p s)/3 := by
  norm_num [cubic,completeLayers,completeLower,lower,n1,dn1,U,Vx,W,Z,
    cc00,cc01,cc02,cc03,cc10,cc11,cc12,cc13,cc20,cc21,cc22,cc23,cc30,cc31,cc32,cc33,dot,radial,radialTarget,numerator,current,density,term,form,ψ,
    restrict,arc,pos,posVec,atY,vCoeff,jterm,scale,hk,hz,show (3:Fin 4).val=3 from rfl]
  field_simp
  ring!

set_option maxHeartbeats 1800000 in
theorem projection2 (x : Params ℝ ι) (p : Position ℝ ι 2) (s : ι) (hk : x.k s ≠ 0) (hz : x.D (fun _ => 0) s = 0) :
    cubic x p s 2 = -(n2 x p s + dn2 x p s)/3 := by
  norm_num [cubic,completeLayers,completeLower,lower,n2,dn2,U,Vx,W,Z,
    cc00,cc01,cc02,cc03,cc10,cc11,cc12,cc13,cc20,cc21,cc22,cc23,cc30,cc31,cc32,cc33,dot,radial,radialTarget,numerator,current,density,term,form,ψ,
    restrict,arc,pos,posVec,atY,vCoeff,jterm,scale,hk,hz,show (3:Fin 4).val=3 from rfl]
  field_simp
  ring!

set_option maxHeartbeats 1800000 in
theorem projection3 (x : Params ℝ ι) (p : Position ℝ ι 2) (s : ι) (hk : x.k s ≠ 0) (hz : x.D (fun _ => 0) s = 0) :
    cubic x p s 3 = -(n3 x p s + dn3 x p s)/3 := by
  norm_num [cubic,completeLayers,completeLower,lower,n3,dn3,U,Vx,W,Z,
    cc00,cc01,cc02,cc03,cc10,cc11,cc12,cc13,cc20,cc21,cc22,cc23,cc30,cc31,cc32,cc33,dot,radial,radialTarget,numerator,current,density,term,form,ψ,
    restrict,arc,pos,posVec,atY,vCoeff,jterm,scale,hk,hz,show (3:Fin 4).val=3 from rfl]
  field_simp
  ring!

end QSR.Integration.Ord.Lead
