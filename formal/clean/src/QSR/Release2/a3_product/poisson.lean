import QSR.Release2.a3_product.principal_phase

/-! Direct Cartesian differentiation of the two conjugated principal symbols. -/
noncomputable section
namespace QSR.ProductPhase
open QSR.LocalJet QSR.FrontCarleman QSR.FrontCarleman.Smooth Set
open scoped Topology

def symmetric (A : Coefficients) := ∀ i j x,A i j x=A j i x
theorem rank_symmetric (d : Smooth) (e g : Components) : symmetric (rankMatrix d e g) := by
  intro i j x
  simp only [rankMatrix,add_val,cn_val,mul_val,eq_comm (a:=i) (b:=j)]
  ring

def constVector (v : V) : Components := fun i => cn (v i)
def nField (p : Smooth) : Components := fun i => D i p
def bil (A : Coefficients) (x u v : V) : ℝ := ∑ i,∑ j,A i j x*u i*v j
def hessian (p : Smooth) (x u v : V) : ℝ := ∑ i,∑ j,D i (D j p) x*u i*v j
def field (A : Coefficients) (f g : Components) : Smooth :=
  total (fun i => total fun j => A i j*f i*g j)
def slope (f : Components) (x w : V) : V := fun i => directional (f i) x w

private theorem field_value (A : Coefficients) (f g : Components) (x : V) :
    field A f g x=bil A x (vector f x) (vector g x) := by simp [field,bil,total_val,mul_val,vector]

private theorem dtotal (k : Fin 3) (f : Components) (x : V) :
    D k (total f) x=∑ i,D k (f i) x := by simp [total,D_add,Fin.sum_univ_three]

private theorem dalong (A : Coefficients) (f g : Components) (x w : V) :
    directional (field A f g) x w=matrixJet A x w (vector f x) (vector g x)+
      bil A x (slope f x w) (vector g x)+bil A x (vector f x) (slope g x w) := by
  simp only [directional,field,dtotal,D_mul,mul_val,matrixJet,bil,vector,slope,Fin.sum_univ_three]
  ring

private theorem bswap (A : Coefficients) (h : symmetric A) (x u v : V) :
    bil A x u v=bil A x v u := by
  simp only [bil,Fin.sum_univ_three,h 1 0 x,h 2 0 x,h 2 1 x]
  ring

private theorem bslope (A : Coefficients) (h : symmetric A) (p : Smooth) (x w v : V) :
    bil A x v (slope (nField p) x w)=hessian p x w (action A x v) := by
  simp only [bil,slope,directional,nField,hessian,action,Fin.sum_univ_three,h 1 0 x,h 2 0 x,h 2 1 x]
  ring

private theorem cn_vec (v x : V) : vector (constVector v) x=v := rfl
private theorem n_vec (p : Smooth) (x : V) : vector (nField p) x=normal p x := rfl
private theorem cn_slope (v x w : V) : slope (constVector v) x w=0 := by
  funext i; simp [slope,constVector,directional,D_cn]

private theorem plus_dir (f g : Smooth) (x w : V) :
    directional (f+g) x w=directional f x w+directional g x w := by
  simp [directional,D_add,add_mul,Finset.sum_add_distrib]
private theorem minus_dir (f g : Smooth) (x w : V) :
    directional (f-g) x w=directional f x w-directional g x w := by
  simp [directional,D_sub,sub_mul,Finset.sum_sub_distrib]
private theorem scalar_dir (t : ℝ) (f : Smooth) (x w : V) :
    directional (cn t*f) x w=t*directional f x w := by
  simp only [directional,D_mul,D_cn,cn_val,zero_mul,zero_add,mul_assoc,Finset.mul_sum]

/-- Real and imaginary parts of p(x,xi+i*tau*dphi) as functions of position,
holding the physical covector xi fixed. -/
def realPart (A : Coefficients) (p : Smooth) (τ : ℝ) (ξ : V) : Smooth :=
  field A (constVector ξ) (constVector ξ) - cn (τ^2)*field A (nField p) (nField p)
def imagPart (A : Coefficients) (p : Smooth) (τ : ℝ) (ξ : V) : Smooth :=
  cn (2*τ)*field A (constVector ξ) (nField p)

private theorem xreal (A : Coefficients) (hs : symmetric A) (p : Smooth) (τ : ℝ) (ξ x w : V) :
    directional (realPart A p τ ξ) x w=matrixJet A x w ξ ξ-
      τ^2*(matrixJet A x w (normal p x) (normal p x)+2*hessian p x w (action A x (normal p x))) := by
  simp only [realPart,minus_dir,scalar_dir,dalong,cn_vec,n_vec,cn_slope,
    bswap A hs x (slope (nField p) x w) (normal p x),bslope A hs]
  simp only [bil,Pi.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,zero_add,add_zero]
  ring

private theorem ximag (A : Coefficients) (hs : symmetric A) (p : Smooth) (τ : ℝ) (ξ x w : V) :
    directional (imagPart A p τ ξ) x w=2*τ*(matrixJet A x w ξ (normal p x)+
      hessian p x w (action A x ξ)) := by
  simp only [imagPart,scalar_dir,dalong,cn_vec,n_vec,cn_slope,bslope A hs]
  simp only [bil,Pi.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,zero_add,add_zero]

def fiberReal (A : Coefficients) (p : Smooth) (τ : ℝ) (x w : V) : ℝ := realPart A p τ w x
def fiberImag (A : Coefficients) (p : Smooth) (τ : ℝ) (x w : V) : ℝ := imagPart A p τ w x

private theorem bmap (A : Coefficients) (x u v : V) : bil A x u v=dot u (action A x v) := by
  simp only [bil,dot,action,Fin.sum_univ_three]; ring

private theorem jointB (A : Coefficients) (x u v w : V) (s : ℝ) :
    bil A x (u+s • v) w=bil A x u w+s*bil A x v w := by
  simp only [bil,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]; ring

/-- Actual derivatives in an arbitrary covector direction at the given physical
frequency; in particular these determine both Hamiltonian position velocities. -/
theorem fiber_derivatives (A : Coefficients) (hs : symmetric A) (p : Smooth) (τ : ℝ) (x ξ w : V) :
    HasDerivAt (fun s : ℝ => fiberReal A p τ x (ξ+s • w)) (2*dot w (action A x ξ)) 0 ∧
    HasDerivAt (fun s : ℝ => fiberImag A p τ x (ξ+s • w)) (2*τ*dot w (action A x (normal p x))) 0 := by
  let n := normal p x
  have r (s : ℝ) : fiberReal A p τ x (ξ+s • w)=
      bil A x ξ ξ-(τ^2)*bil A x n n+2*bil A x w ξ*s+bil A x w w*s^2 := by
    simp only [fiberReal,realPart,sub_val,mul_val,cn_val,field_value,cn_vec,n_vec,jointB]
    rw [bswap A hs x ξ (ξ+s • w),jointB,bswap A hs x w (ξ+s • w),jointB,bswap A hs x ξ w]
    dsimp [n]; ring
  have i (s : ℝ) : fiberImag A p τ x (ξ+s • w)=
      2*τ*bil A x ξ n+(2*τ*bil A x w n)*s := by
    simp only [fiberImag,imagPart,mul_val,cn_val,field_value,cn_vec,n_vec,jointB]
    dsimp [n]; ring
  simp_rw [r,i,bmap]
  constructor
  · convert ((hasDerivAt_const (0:ℝ) _).add ((hasDerivAt_id (0:ℝ)).const_mul _)).add
      (((hasDerivAt_id (0:ℝ)).pow 2).const_mul (_ : ℝ)) using 1; simp [n]
  · convert (hasDerivAt_const (0:ℝ) _).add ((hasDerivAt_id (0:ℝ)).const_mul (_ : ℝ)) using 1; simp [n]

/-- Canonical bracket, with position velocities obtained by fiber_derivatives. -/
def poisson (A : Coefficients) (p : Smooth) (τ : ℝ) (x ξ : V) : ℝ :=
  directional (imagPart A p τ ξ) x ((2:ℝ) • action A x ξ) -
    directional (realPart A p τ ξ) x ((2*τ) • action A x (normal p x))

private theorem jet_scale (A : Coefficients) (x w u v : V) (a b c : ℝ) :
    matrixJet A x (a • w) (b • u) (c • v)=a*b*c*matrixJet A x w u v := by
  simp only [matrixJet,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]; ring

private theorem scale₁ (A : Coefficients) (x w u v : V) (a : ℝ) :
    matrixJet A x (a • w) u v=a*matrixJet A x w u v := by
  simpa using jet_scale A x w u v a 1 1

private theorem hs₁ (p : Smooth) (x w v : V) (a : ℝ) :
    hessian p x (a • w) v=a*hessian p x w v := by
  simp only [hessian,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]; ring

theorem poisson_expansion (A : Coefficients) (hs : symmetric A) (p : Smooth) (τ : ℝ) (x ξ : V) :
    let n := normal p x
    let av := action A x ξ
    let an := action A x n
    poisson A p τ x ξ=4*τ*(form p x av+τ^2*form p x an+
      matrixJet A x av ξ n-matrixJet A x an ξ ξ/2+τ^2*matrixJet A x an n n/2) := by
  dsimp only
  simp only [poisson,ximag A hs,xreal A hs,scale₁,hs₁]
  simp only [form,hessian]
  ring

private theorem smul_action (A : Coefficients) (x v : V) (s : ℝ) : action A x (s • v)=s • action A x v := by
  funext i; simp only [action,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]; ring

private theorem smul_form (p : Smooth) (x v : V) (s : ℝ) : form p x (s • v)=s^2*form p x v := by
  simp only [form,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]; ring

private theorem smul_principal (A : Coefficients) (x v : V) (s : ℝ) :
    principal A x (s • v)=s^2*principal A x v := by
  simp only [principal,dot,smul_action,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]; ring

private theorem n_exp (S : Smooth) (x : V) (lam : ℝ) :
    normal (expScale (-lam) S) x=(-(lam*expScale (-lam) S x)) • normal S x := by
  funext i; simp only [normal,expScale_d,Pi.smul_apply,smul_eq_mul]; ring

/-- Evaluate the actually differentiated conjugated symbol at the normalized
physical frequency, retaining the positive scalar factor and all dA terms. -/
theorem poisson_convexified (A : Coefficients) (hs : symmetric A) (S : Smooth)
    (x v : V) (lam τ : ℝ) :
    let φ := expScale (-lam) S
    let k := lam*φ x
    poisson A φ τ x ((τ*k) • v)=4*τ^3*k^3*normalizedBracket A S x v lam := by
  dsimp only
  rw [poisson_expansion A hs]
  simp only [n_exp,smul_action,smul_form,jet_scale,expScale_form,normalizedBracket,cost]
  change _=4*τ^3*(lam*expScale (-lam) S x)^3*
    (lam*((directional S x (action A x v))^2+(directional S x (action A x (normal S x)))^2)-
      (form S x (action A x v)+form S x (action A x (normal S x))+
      matrixJet A x (action A x v) v (normal S x)-matrixJet A x (action A x (normal S x)) v v/2+
      matrixJet A x (action A x (normal S x)) (normal S x) (normal S x)/2))
  ring

/-- Both physical symbols, differentiated in x and xi, have a common positive
Poisson bracket on their zero sets for a whole neighborhood and every tau>0. -/
theorem common_physical_poisson (d : Smooth) (e g : Components) (S : Smooth) {y : V}
    (small : rankSize d e g y<1) (regular : 0<normSq (normal S y)) :
    ∃ L : ℝ, 0<L ∧ ∀ᶠ x in 𝓝 y, ∀ lam≥L, ∀ t : Smooth, (t=cn 0 ∨ t=d) →
      ∀ τ>0, ∀ ξ : V, let φ := expScale (-lam) S
      let A := rankMatrix t e g
      realPart A φ τ ξ x=0 →
      4*τ^3*(lam*φ x)^3≤poisson A φ τ x ξ := by
  obtain ⟨L,lp,localBound⟩ := common_rank_and_laplace d e g S small regular
  refine ⟨L,lp,?_⟩
  filter_upwards [localBound] with x hx
  intro lam hlam t ht τ hτ ξ φ A char
  let k := lam*φ x
  have kp : 0<k := mul_pos (lp.trans_le hlam) (Real.exp_pos _)
  have tp := mul_pos hτ kp
  let v := (τ*k)⁻¹ • ξ
  have scale : (τ*k) • v=ξ := by dsimp only [v]; rw [smul_smul,mul_inv_cancel₀ tp.ne',one_smul]
  have energy : principal A x ξ=τ^2*principal A x (normal φ x) := by
    simpa only [realPart,sub_val,mul_val,cn_val,field_value,cn_vec,n_vec,bmap,sub_eq_zero,principal] using char
  rw [←scale,smul_principal A x v (τ*k)] at energy
  have gradId : normal φ x=(-k) • normal S x := n_exp S x lam
  rw [gradId,smul_principal A x (normal S x) (-k)] at energy
  have eqv : principal A x v=principal A x (normal S x) := by
    apply (mul_left_cancel₀ (pow_ne_zero 2 tp.ne'))
    calc (τ*k)^2*principal A x v = _ := energy
         _ = (τ*k)^2*principal A x (normal S x) := by ring
  have positive := hx lam hlam t ht v eqv
  have eval := poisson_convexified A (rank_symmetric t e g) S x v lam τ
  change poisson A φ τ x ((τ*k) • v)=4*τ^3*k^3*normalizedBracket A S x v lam at eval
  rw [scale] at eval
  rw [eval]
  exact le_mul_of_one_le_right (by positivity : 0≤4*τ^3*k^3) positive

#print axioms fiber_derivatives
#print axioms poisson_convexified
#print axioms common_physical_poisson
end QSR.ProductPhase
