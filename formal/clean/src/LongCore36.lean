import Assembly35

/-! Split the longitude convolution into two middle products and one
tangential endpoint. Both series use the degree-three truncation. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.Long
open QSR.Projection QSR.Projection.Gauged
set_option maxHeartbeats 2050000

variable {F : Type} [Field F]

private theorem p10 {α : Type} (x : Params F α) (p : Position F α 2) (q : Position F α 3) (s : α) :
    pos x p q s 1 0 = (0,1/x.k s,x.k s*x.S s) := rfl
private theorem p11 {α : Type} (x : Params F α) (p : Position F α 2) (q : Position F α 3) (s : α) :
    pos x p q s 1 1 = (0,0,x.k s) := rfl

noncomputable def mix (N V : Series (Vec F)) (i j : ℕ) :=
  dot (N 1 i) (V 2 j) + dot (N 2 j) (V 1 i)

theorem split_three (N V : Series (Vec F))
    (z : V 0 0 = (1,0,0)) (a : ∀ i, 0 < i → V 0 i = 0)
    (b : ∀ i, 1 < i → V 1 i = 0) (c : V 2 3 = 0) (d : ∀ i, V 3 i = 0)
    (e : N 1 2 = 0) (f : N 1 3 = 0) (g : N 2 3 = 0) :
    conv dot N V 3 0 = mix N V 0 0 + (N 3 0).1 ∧
    conv dot N V 3 1 = mix N V 0 1 + mix N V 1 0 + (N 3 1).1 ∧
    conv dot N V 3 2 = mix N V 0 2 + mix N V 1 1 + (N 3 2).1 ∧
    conv dot N V 3 3 = mix N V 1 2 + (N 3 3).1 := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [conv,Finset.sum_range_succ,mix,dot,z,a 1 (by decide),a 2 (by decide),
      a 3 (by decide),b 2 (by decide),b 3 (by decide),c,d,e,f,g] <;> ring

variable {ι : Type} (x : Params F ι) (p : Position F ι 2) (s : ι)

theorem off_plane :
    let N := numerator x 3 (pos x p (emptyPos 3)) s
    N 1 2 = 0 ∧ N 1 3 = 0 ∧ N 2 3 = 0 := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [numerator,conv,Finset.sum_range_succ,restrict,scale,jterm,
      current,density,term,form,Gauged.ψ]

theorem sum_columns [CharZero F] (hk : x.k s ≠ 0) (hz : x.D (fun _ => 0) s = 0) :
    let P := pos x p (emptyPos 3)
    let N := numerator x 3 P s
    let V := restrict 3 (arc x P s)
    let X := (frame x).BX s
    let Y := (frame x).BY s
    (N 1 0).2.1+(V 1 0).2.1 = 2*X.2.1 ∧
    (N 1 0).2.2+(V 1 0).2.2 = 2*X.2.2-x.b*x.k s ∧
    (N 1 1).2.1+(V 1 1).2.1 = 2*Y.2.1+x.a/x.k s ∧
    (N 1 1).2.2+(V 1 1).2.2 = 2*Y.2.2+x.a*(x.k s*x.S s) := by
  obtain ⟨bx,byc⟩ := magnetic_columns x s hk hz
  dsimp only
  rw [bx,byc]
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [numerator,conv,Finset.sum_range_succ,restrict,scale,jterm,
      current,density,term,form,Gauged.ψ,arc,p10,p11,hz] <;> ring

end QSR.Integration.Ord.AxisField.Third.Long
