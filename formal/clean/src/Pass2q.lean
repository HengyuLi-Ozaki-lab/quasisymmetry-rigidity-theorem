import Match2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem pass2q {O : ValuationSubring K} (co : ConstantsIn O)
    {η G D B Y V C M N : K} {g d y v c : ResidueField O}
    (ne : η≠0) (rg : Reduces O G g) (ng : g≠0) (rd : Reduces O D d) (nd : d≠0)
    (rb : Reduces O (η*B) 0) (ry : Reduces O Y y) (rv : Reduces O V v) (rc : Reduces O C c)
    (em : M = D^3 * (-(G*η*V)))
    (en : N = D^3 * (G*C) + 3*D^2*B*(-(G*η*V)))
    (cut : Tiny134 O (η^2) (G*(D+η*B)^3*(η^2*Y) - η*M - η^2*N)) :
    Reduces O (Y+V) c := by
  have eq : (G*(D+η*B)^3*(η^2*Y) - η*M - η^2*N)/η^2 =
      G*((D+η*B)^3*Y + D^3*V - D^3*C + 3*D^2*(η*B)*V) := by
    rw [em,en,div_eq_iff (pow_ne_zero _ ne)]
    ring
  unfold Tiny134 at cut
  rw [eq] at cut
  have th : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have key := rg.mul ((((((rd.add rb).pow 3).mul ry).add ((rd.pow 3).mul rv)).sub
     ((rd.pow 3).mul rc)).add (((th.mul (rd.pow 2)).mul rb).mul rv))
  have zero := key.unique cut
  rw [add_zero,mul_zero,zero_mul,add_zero,← mul_add,← mul_sub] at zero
  have vc := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left ng)).resolve_left (pow_ne_zero _ nd))
  rw [← vc]
  exact ry.add rv

theorem one_scaling2q (p t w A J X Y B η : K) (ne : η≠0) :
    obs2k p t w A J (η⁻¹*X) (η⁻¹*Y) (η⁻¹*B) 1 =
      η⁻¹*obs2k p t w A J X Y B η ∧
    rOne2k p t w A J (η⁻¹*X) (η⁻¹*Y) (η⁻¹*B) 1 =
      η⁻¹*rOne2k p t w A J X Y B η := by
  constructor
  · apply mul_left_cancel₀ ne
    rw [mul_inv_cancel_left₀ ne]
    unfold obs2k
    field_simp
    <;> ring
  · apply mul_left_cancel₀ ne
    rw [mul_inv_cancel_left₀ ne]
    unfold rOne2k
    field_simp
    <;> ring

theorem pass_head2q (a b l r5 r6 r7 r8 s p t w X Y B η : K)
    (ns : s≠0) (nt : t≠0) (ne : η≠0) :
    let x := η⁻¹*X
    let y := η⁻¹*Y
    let z := η⁻¹*B
    let u := p+2
    let D := 4*u
    let G := s^2*t^3
    let M := headOne2q a l r5 s u t w x y z
    let N := headTwo2q a b l r5 r6 r7 r8 s u t w x y z
    let A := s/t^2
    let j := a*(3*l-r5)/s
    let O₁ := η⁻¹*η⁻¹*obs2k p t w A j X Y B η
    let S₁ := η⁻¹*η⁻¹*rOne2k p t w A j X Y B η
    let V := 8*u*t*(5*p*O₁+S₁)
    let C := t*data2q a b l r5 r6 r7 r8 s p t w x y z
    M = D^3 * (-(G*η*V)) ∧ N = D^3*(G*C) + 3*D^2*z*(-(G*η*V)) := by
  intro x y z u D G M N A j O₁ S₁ V C
  have e : line2q a l r5 s u t w x y z = -(G*η*V) := by
    unfold x y z u
    rw [line_spec2q _ _ _ _ _ _ _ _ _ _ ns nt,add_sub_cancel_right]
    have eq := one_scaling2q p t w (s/t^2) (a*(3*l-r5)/s) X Y B η ne
    rw [eq.1,eq.2]
    unfold G V O₁ S₁ A j u
    generalize obs2k p t w (s/t^2) (a*(3*l-r5)/s) X Y B η = o
    generalize rOne2k p t w (s/t^2) (a*(3*l-r5)/s) X Y B η = r
    field_simp
    <;> ring
  have q : square2q a b l r5 r6 r7 r8 s u t w x y z = G*C := by
    unfold u
    rw [square_spec2q _ _ _ _ _ _ _ _ _ _ _ _ _ _ ns nt,add_sub_cancel_right]
    <;> rfl
  unfold M N
  rw [headOne_spec2q,headTwo_spec2q,e,q]
  exact ⟨rfl,rfl⟩

end QSR.Integration.Ord.AxisField.Lower
