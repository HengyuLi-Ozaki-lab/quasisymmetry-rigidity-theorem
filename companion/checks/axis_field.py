"""One command for the position recurrence, the pole selection and the fast pair."""
import ordinary,velocity,poleresidue,poleforms,fastpair
if __name__=='__main__':
    ordinary.verify()
    velocity.verify()
    poleresidue.main()
    fastpair.main(poleforms.prepare())
    print('PASS all ordinary-axis and two fast-case calculations')
