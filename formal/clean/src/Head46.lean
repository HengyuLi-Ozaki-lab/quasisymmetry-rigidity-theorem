import Assembly44

/-! Leading quadratic coefficient at a radial pole. In the affine case
one can choose the radial chart with scaled radius identically one. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fiber
open IsLocalRing
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000
variable {F : Type} [Field F] [Algebra ℂ F]
variable {d : Derivation ℂ F F} {k j : F} (f : Fiber d k j)

theorem head_zero (top : f.TopDrop) (tr : Transcendental (layer d k j 1) f.s)
    (am : ∃ a b : F, a ∈ layer d k j 1 ∧ b ∈ layer d k j 1 ∧ f.m = a + b*f.s)
    {c : F} (hc : c ∈ layer d k j 1) (el : f.W 1 (f.ell - c*f.s^2)) :
    c = 0 ∨ f.N^2*c + 1 = 0 := by
  obtain ⟨V,EV,out⟩ := place_of_transcendental (layer d k j 1) tr
  obtain ⟨e,one,ne,res⟩ := pole_inverse out
  obtain ⟨a,b,ha,hb,em⟩ := am
  have mV : (e:F) * f.m ∈ V := by
    rw [em,mul_add,mul_left_comm _ b,one,mul_one]
    exact V.add_mem _ _ (V.mul_mem _ _ e.property (EV _ ha)) (EV _ hb)
  let t : Scale V f.s f.m := ⟨e,1,⟨_,mV⟩,ne,res,one.symm,rfl,.inl rfl⟩
  obtain ⟨u,v,uv,small⟩ := W.linear_scaled el EV t (by decide)
  rw [small (by decide),pow_one] at uv
  change (e:F)*(f.ell-c*f.s^2) = 0*_+(v:F) at uv
  rw [zero_mul,zero_add] at uv
  let l := restrictBase EV ⟨c,hc⟩ + e*v
  have eq : (l:F) = (t.e:F)^2*f.ell := by
    change c + (e:F)*(v:F) = (e:F)^2*f.ell
    rw [← uv]
    linear_combination -c*((e:F)*f.s+1)*one
  have rl : residue V l = reduceBase EV ⟨c,hc⟩ := by
    unfold l
    rw [map_add,map_mul,res,zero_mul,add_zero]
    rfl
  have rt : residue V t.s = 1 := map_one _
  have z := top.res EV t eq
  rw [rl,rt,one_pow] at z
  have h : reduceBase EV ⟨c*(f.N^2*c+1),
      mul_mem hc (add_mem (mul_mem (pow_mem f.Nz_mem.1 2) hc) (one_mem _))⟩ = 0 := by
    let C : layer d k j 1 := ⟨c,hc⟩
    let n : layer d k j 1 := ⟨f.N,f.Nz_mem.1⟩
    change reduceBase EV (C*(n^2*C+1)) = 0
    rw [map_mul,map_add,map_mul,map_pow,map_one]
    exact z
  exact mul_eq_zero.mp (not_not.mp fun hne => reduce_ne EV _ hne h)

end QSR.Integration.Ord.AxisField.Fiber
