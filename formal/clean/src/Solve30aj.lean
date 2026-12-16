import Level0aj
import Algebra0aj
import ReadA30aj
import ReadB30aj
import ReadC30aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
set_option maxHeartbeats 230000000
set_option maxRecDepth 160000
variable {F : Type} [Field F] [CharZero F] {β : ℚ}
variable {a b l p q r α ι C : F}


theorem peakA3 (a b l w p q r α β ι : F)  :
    residualA3 (records a b l w p q r α β 1 0 ι)=
      4*ι*(β-1)*headA (α+β) β := by
  change ((1*((((-40)*ι)+(α*(((40*ι)+(α*(((8*ι)*β)-(8*ι))))+(β*(((16*ι)*β)-(56*ι))))))+(β*((76*ι)+(β*(((8*ι)*β)-(44*ι)))))))+(0*(((-6)*a)+(β*((((4*a)*β)+(a*(10-(8*p))))+((4*b)*r))))))=_
  unfold headA
  ring

theorem peakB3 (a b l w p q r α β ι : F)  :
    residualB3 (records a b l w p q r α β 1 0 ι)=
      16*a*(β-1)*headB (α+β) β := by
  change ((1*(((2304*a)+(α*((((-2080)*a)+(α*(((640*a)+(α*(((64*a)*β)-(64*a))))+(β*(((224*a)*β)-(864*a))))))+(β*((3568*a)+(β*(((256*a)*β)-(1744*a))))))))+(β*(((-4800)*a)+(β*((3360*a)+(β*(((96*a)*β)-(960*a)))))))))+(0*((a*((a*(((64*ι)*p)-(64*ι)))-(((32*b)*ι)*r)))+(β*((a*((a*((((-192)*ι)*p)+(176*ι)))+(((96*b)*ι)*r)))+(β*(((((-48)*(a^2))*ι)*β)+(a*((a*(((128*ι)*p)-(64*ι)))-(((64*b)*ι)*r))))))))))=_
  unfold headB
  ring

theorem baseA3 (a b l w p q r β C ι : F)  :
    residualA3 (records a b l w p q r 3 β C 1 ι)=
      lineA β a (2*a*p-b*r) (ι*C) := by
  change ((C*((((-40)*ι)+(3*(((40*ι)+(3*(((8*ι)*β)-(8*ι))))+(β*(((16*ι)*β)-(56*ι))))))+(β*((76*ι)+(β*(((8*ι)*β)-(44*ι)))))))+(1*(((-6)*a)+(β*((((4*a)*β)+(a*(10-(8*p))))+((4*b)*r))))))=_
  unfold lineA
  ring

theorem baseB3 (a b l w p q r β C ι : F) (sq : ι^2= -1) :
    ι*residualB3 (records a b l w p q r 3 β C 1 ι)=
      a*lineB β a (2*a*p-b*r) (ι*C) := by
  change ι*((C*(((2304*a)+(3*((((-2080)*a)+(3*(((640*a)+(3*(((64*a)*β)-(64*a))))+(β*(((224*a)*β)-(864*a))))))+(β*((3568*a)+(β*(((256*a)*β)-(1744*a))))))))+(β*(((-4800)*a)+(β*((3360*a)+(β*(((96*a)*β)-(960*a)))))))))+(1*((a*((a*(((64*ι)*p)-(64*ι)))-(((32*b)*ι)*r)))+(β*((a*((a*((((-192)*ι)*p)+(176*ι)))+(((96*b)*ι)*r)))+(β*(((((-48)*(a^2))*ι)*β)+(a*((a*(((128*ι)*p)-(64*ι)))-(((64*b)*ι)*r))))))))))=_
  unfold lineB
  linear_combination 16*a*(β-1)*(8*a*p*β-4*a*p-3*a*β^2-7*a*β+4*a-4*b*r*β+2*b*r)*sq

theorem baseC3 (a b l w p q r β C ι : F) (sq : ι^2= -1) :
    ι*residualC3 (records a b l w p q r 3 β C 1 ι)=
      a*lineC β a (2*a*p-b*r) (ι*C) := by
  change ι*((C*((((-25920)*a)+(3*(((11808*a)+(3*(((192*a)+(3*((((-768)*a)+(3*((((-96)*a)*β)+(96*a))))+(β*((((-384)*a)*β)+(1152*a))))))+(β*(((-1872)*a)+(β*((((-480)*a)*β)+(2160*a))))))))+(β*(((-17904)*a)+(β*((6096*a)+(β*((((-192)*a)*β)+(192*a))))))))))+(β*((52704*a)+(β*(((-35424)*a)+(β*((((-864)*a)*β)+(9504*a)))))))))+(1*((a*((a*((((-576)*ι)*p)+(480*ι)))+(((288*b)*ι)*r)))+(β*((a*((a*(((2016*ι)*p)-(624*ι)))-(((1008*b)*ι)*r)))+(β*((((624*(a^2))*ι)*β)+(a*((a*((((-864)*ι)*p)-(1056*ι)))+(((432*b)*ι)*r))))))))))=_
  unfold lineC
  linear_combination -48*a*(β-2)*(18*a*p*β-6*a*p-13*a*β^2-4*a*β+5*a-9*b*r*β+3*b*r)*sq

end QSR.Integration.Ord.AxisField.Lower.Double0aj
