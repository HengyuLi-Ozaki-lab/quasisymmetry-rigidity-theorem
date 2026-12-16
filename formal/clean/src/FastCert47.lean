import Assembly44

/-! Exact elimination of the three selected limits, including infinity. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField
set_option maxHeartbeats 1100000
variable {F : Type} [Field F]

def LimitRows (d v t : F) : Prop :=
  t^2 + 11*t*v*d + 27*v^2*d^2 - 100*d^4 = 0 ∧
  -28*t*v*d + v^4 - 92*v^2*d^2 + 2560*d^4 = 0 ∧
  12*t*v^3 + 796*t*v*d^2 + 73*v^4*d + 5380*v^2*d^3 + 16960*d^5 = 0

variable [CharZero F]

theorem no_affine_limit {v t : F} (rows : LimitRows 1 v t) : False := by
  obtain ⟨a,b,c⟩ := rows
  let x := v^2
  have p : 3*x^3+434*x^2+27032*x+628160 = 0 := by
    unfold x
    linear_combination 7*c+(3*v^2+199)*b
  have q : x^4+124*x^3+6416*x^2+239040*x+6553600 = 0 := by
    unfold x
    linear_combination 784*v^2*a+(v^4-92*v^2+2560+28*t*v+308*v^2)*b
  have bad : (152466043564441600:F) = 0 := by
    linear_combination
      (-16880261*x^3-1146275984*x^2-43364770256*x-1872928392960)*p+
      (50640783*x^2+4485404134*x+202783926832)*q
  norm_num at bad

theorem no_limit {d v t : F} (chart : d = 1 ∨ d = 0 ∧ v = 1) (rows : LimitRows d v t) :
    False := by
  rcases chart with rfl|⟨rfl,rfl⟩
  · exact no_affine_limit rows
  · have bad := rows.2.1
    norm_num at bad

end QSR.Integration.Ord.AxisField
