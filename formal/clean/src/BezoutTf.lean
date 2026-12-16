import FinalTK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastTf
set_option maxHeartbeats 6000000

theorem one_false {X H E : ℝ} (lab : CommonTK.Trio X H)
    (u : (2+6*E-5)*(X-3*(2+6*E)+1)=3)
    (v : 1088*E^2-88*E*X+384*E+3*X^2/2-8*X+8=H) : False := by
  rcases lab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have impossible : (1:ℝ)=0 := by
      linear_combination (162711/2796848 - 1626237*E/1398424)*u + (77301/1398424 - 2582847*E/22374784)*v
    exact one_ne_zero impossible
  · have impossible : (1:ℝ)=0 := by
      linear_combination (549179253553733*E/5895456186984744 + 559802909789761/11790912373969488)*u + (290741957763741*E/31442432997251968 - 14688516925181/3930304124656496)*v
    exact one_ne_zero impossible
  · have impossible : (1:ℝ)=0 := by
      linear_combination (1029541631888*E/70116757247919 + 2330072945123/70116757247919)*u + (34065715761*E/23372252415973 - 61599516517/93489009663892)*v
    exact one_ne_zero impossible

end QSR.Integration.Ord.AxisField.Lower.FastTf
