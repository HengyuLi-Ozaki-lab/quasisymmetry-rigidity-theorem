import ClockW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

/-- All rates use the clock ρ = X⁻¹. The symbol z is a times the ratio
of the leading torsion to the logarithmic curvature speed. -/
structure FaceW2 (O : ValuationSubring K) (co : ConstantsIn O)
    (v t p c q e : ResidueField O) : Prop where
  nt : t ≠ 0
  nv : v ≠ 0
  moving : c ≠ 2
  speed : Reduces O ((X h)⁻¹*(k h)^2) t
  curvature : Reduces O ((X h)⁻¹^2*δ (X h)) p
  torsion : Reduces O ((X h)⁻¹*y68 h) c
  dp : Pair74 h O (X h)⁻¹ 1 p q
  dc : Pair74 h O (X h)⁻¹ 1 c e
  dv : Pair74 h O (X h)⁻¹ 1 v (v*(c-2))
  dt : Pair74 h O (X h)⁻¹ 1 t (t*(2-p))
  dz : Pair74 h O (X h)⁻¹ 1 (t*v) (t*v*(c-p))
  row : (t*v)^2*(e+p*c-2*c+2*c^2)+(putConstant co (m.a:ℂ))^2*(q+3*p^2-2*p)=0

theorem faceW2 (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (st : Reduces O (k h)⁻¹ 0) (nx : X h ≠ 0) (g : Tangent69 h O (X h)⁻¹)
    {w v t s : ResidueField O} (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (ht : Reduces O ((X h)⁻¹*(k h)^2) t) (hs : Reduces O ((X h)⁻¹*δ (U h)) s)
    (nt : t ≠ 0) (ns : s ≠ 0) :
    ∃ p c q e, FaceW2 h O co v t p c q e := by
  let ρ := (X h)⁻¹
  have rx : ρ*X h=1 := inv_mul_cancel₀ nx
  have hx : Reduces O (ρ*X h) 1 := by rw [rx]; exact Reduces.one O
  have datum (z : K) (m : z ∈ O) : ∃ a, Reduces O z a := ⟨_,Reduces.self (⟨_,m⟩ : O)⟩
  obtain ⟨my,md,me,mf⟩ := xy70 h g
  obtain ⟨c,hc⟩ := datum _ my
  obtain ⟨p,hp⟩ := datum _ md
  obtain ⟨b,hb⟩ := datum _ me
  obtain ⟨f,hf⟩ := datum _ mf
  change Reduces O (ρ*y68 h) c at hc
  change Reduces O (ρ^2*δ (X h)) p at hp
  change Reduces O (ρ^2*δ (y68 h)) b at hb
  change Reduces O (ρ^3*δ (δ (X h))) f at hf
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mu := l (first_coords h).2.2.1
  have mx := l (first_coords h).2.2.2
  have mk : k h ∈ intrinsic h := (intrinsic_jets h 0).1
  have ym : y68 h ∈ intrinsic h :=
    add_mem (div_mem (intrinsic_stable h _ mu) mu) (mul_mem (natCast_mem (intrinsic h) 2) mx)
  have mρ : ρ ∈ intrinsic h := g.inside
  have dr : δ ρ = -(ρ^2*δ (X h)) := by
    unfold ρ
    rw [Derivation.leibniz_inv]
    simp only [smul_eq_mul,div_eq_mul_inv]
    ring
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have rv := (u70 h co hu hx hc hp hb).1
  rw [mul_one] at rv
  have nv : v ≠ 0 := left_ne_zero_of_mul (show v*(c-2) ≠ 0 by rwa [rv.unique hs])
  have nc : c ≠ 2 := sub_ne_zero.mp (right_ne_zero_of_mul
    (show v*(c-2) ≠ 0 by rwa [rv.unique hs]))
  have pv : Pair74 h O ρ 1 v (v*(c-2)) :=
    ⟨_,mu,by rw [one_mul]; exact hu,by rw [one_mul]; exact rv⟩
  have pt : Pair74 h O ρ 1 t (t*(2-p)) := by
    refine ⟨_,mul_mem mρ (pow_mem mk 2),by rw [one_mul]; exact ht,?_⟩
    have dk : ρ*δ (k h) = k h := by
      change ρ*(δ (k h)/k h) = 1 at rx
      rw [← mul_div_assoc] at rx
      exact (div_eq_one_iff_eq (inc_ne (curvature_nonzero h))).mp rx
    rw [one_mul,Derivation.leibniz,Derivation.leibniz_pow,dr]
    simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
    convert ht.mul (two.sub hp) using 1
    change ρ*(ρ*(2*(k h*δ (k h)))+(k h)^2*-(ρ^2*δ (X h))) = ρ*(k h)^2*(2-ρ^2*δ (X h))
    linear_combination 2*ρ*k h*dk
  have pd : Pair74 h O ρ 1 p (f-2*p^2) := by
    refine ⟨_,mul_mem (pow_mem mρ 2) (intrinsic_stable h _ mx),by rw [one_mul]; exact hp,?_⟩
    rw [one_mul,Derivation.leibniz,Derivation.leibniz_pow,dr]
    simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
    convert hf.sub (two.mul (hp.pow 2)) using 1
    ring
  have pc : Pair74 h O ρ 1 c (b-p*c) := by
    refine ⟨_,mul_mem mρ ym,by rw [one_mul]; exact hc,?_⟩
    rw [one_mul,Derivation.leibniz,dr,smul_eq_mul,smul_eq_mul]
    convert hb.sub (hp.mul hc) using 1
    ring
  refine ⟨p,c,f-2*p^2,b-p*c,nt,nv,nc,ht,hp,hc,pd,pc,pv,pt,?_,?_⟩
  · convert pt.times pv using 1
    ring
  have ne : (k h)⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have lt : Reduces O ((k h)⁻¹^2 / (k h)⁻¹^2) 1 := by rw [div_self ne];exact Reduces.one O
  have le : Reduces O (ρ/(k h)⁻¹^2) t := by rw [inv_pow,div_inv_eq_mul]; exact ht
  have row := transfer70 h r co st g hw hu hx hc hp hb hf rows ne lt le
  linear_combination row

end QSR.Integration.Ord.AxisField.Lower

