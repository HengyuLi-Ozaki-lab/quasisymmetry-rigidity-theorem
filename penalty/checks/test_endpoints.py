"""BD: finite kinematic identities, re-marking, bounds, and failures."""
from fractions import Fraction as Q
import unittest
import numpy as np
from geometry_bound import slope,forward,inverse,ETA,read,TARGET
from endpoints import check_majorants,estimate

class FiniteJets(unittest.TestCase):
    def test_exact_algebra_and_signs(self):
        # Generic matrices and derivatives, not asserted to be an equilibrium.
        # Subtract the exact defects before comparing the two sides of the formulas.
        g=np.random.default_rng(7031)
        check_majorants()
        for _ in range(250):
            h=.1*g.random()
            P=g.normal(size=(3,3));P*=h/np.sum(abs(P))
            m=np.r_[g.normal(),1.,g.normal()]
            c=h*g.normal(size=3)
            k=1+h*g.uniform(-1,1)
            R=1+.03*g.normal()
            G=np.eye(3)+P
            det=np.linalg.det(G)
            a=1/det
            v=np.sqrt(k*a)-1
            self.assertLessEqual(abs(det-1),1.06*h)
            self.assertLessEqual(abs(a-1),1.2*h)
            self.assertLessEqual(abs(v),1.25*h)
            s=P+P.T
            minor=.5*(np.trace(P)**2-np.trace(P@P))+np.linalg.det(P)
            X=-2*(det-1)*v-det*v*v
            self.assertAlmostEqual(R*(np.trace(P)+2*v),R*(X-minor+k-1),13)
            radial=g.normal(size=3)
            exact=R*(G.T@G@(m+c)/det-m-R*radial)
            linear=R*(s@m+2*v*m-R*radial)
            nonlinear=(v*v-(k-1)*(a-1))*m+((a-1)*s+a*P.T@P)@m+(a*(G.T@G)-np.eye(3))@c
            # (1-k)m+c is axisymmetric and is dropped by the nonzero projection.
            np.testing.assert_allclose(exact-linear,R*(nonlinear+c+(1-k)*m),atol=5e-14)
            grad=g.normal(size=3)
            q,dq=g.normal(),g.normal()*.02
            exact=R*(m+c)@grad-R**2*((q+dq)*det-q)
            linear=R*m@grad+2*R**2*q*v
            self.assertAlmostEqual(linear-exact,
                       R**2*(q*X+dq*(det-1)+q*(k-1)+dq)-R*c@grad,13)

    def test_axis_rotation(self):
        # A tilted circle has a second harmonic about the old axis even when
        # its field is an isometric copy. No penalty may be assigned to it.
        phi=np.arange(4096)*2*np.pi/4096
        for ang in (.0005,.002,.008):
            u=(np.cos(ang)-1)*np.sin(phi)**2
            z=np.sin(ang)*np.sin(phi)
            r=1/np.sqrt(1+(np.tan(ang)*np.sin(phi))**2)
            Z=np.tan(ang)*np.sin(phi)*r
            for n in [2,3,4,5]:
                vec=lambda x,y:np.array([2*np.mean(x*np.cos(n*phi)),2*np.mean(y*np.sin(n*phi))])
                d=vec(r-1,Z);label=vec(u,z)
                if n==2:self.assertAlmostEqual(d[0]/ang**2,.25,places=4)
                if n==3:self.assertAlmostEqual(d[1]/ang**3,.125,places=4)
                self.assertLess(np.linalg.norm(d-label),6*(5*ang)**2)
                pred=forward("ITER01-"+str(n),[Q(float(v)) for v in d],Q(1,10),6,Q(2),Q(5*ang),Q(0))
                self.assertEqual(Q(pred["RMS_lo"]),0)

    def test_taylor_cone(self):
        for name in read(TARGET)["cases"]:
            R,p,B,K=Q(1,10),6,Q(2),Q(100)
            a=slope(name,R,p,B,K)
            cap=Q(a["axis_range_hi_inclusive"])
            for d in [cap,cap/4]:
                rho=slope(name,R,p,B,K,True)
                self.assertGreaterEqual(Q(rho["axis_range_hi_inclusive"]),cap)
                z=forward(name,[d,Q(0)],R,p,B,K*d,K*d)
                self.assertGreaterEqual(Q(z["RMS_lo"])+Q(1,10**24),d*Q(a["slope_lo"]))
                ans=inverse(name,VK:=Q(5,4)*K*d*B,R,p,B,K*d,K*d)
                self.assertGreaterEqual(Q(ans["axis"]["upper"]),d)
                self.assertGreater(VK,0)

    def test_inverse(self):
        R,p,B=Q(1,10),5,Q(2)
        name="ITER01-3"
        a=inverse(name,Q(0),R,p,B,Q(0),Q(0))
        self.assertEqual(Q(a["axis"]["upper"]),0)
        self.assertEqual(Q(a["quadratic"]["upper"]),0)
        eps=Q(1,10**7)
        x=inverse(name,eps,R,p,B,Q(0),Q(0))
        self.assertGreater(Q(x["axis"]["upper"]),0)
        # With M=0 the inequality can be inverted at the single radius R.
        d=2*Q(x["axis"]["upper"])
        y=forward(name,[d,Q(0)],R,p,B,Q(0),Q(0))
        self.assertGreater(Q(y["RMS_lo"]),eps)
        b=inverse(name,Q(0),R,p,B,Q(1,1000),Q(1,1000))
        self.assertGreater(Q(b["axis"]["upper"]),0)
        self.assertEqual(Q(b["axis"]["test_radius"]),0)

    def test_thresholds(self):
        bad=[(Q(0),5,Q(1),0,0),(Q(1,10),3,Q(1),0,0),(Q(1,10),4,Q(9,10),0,0),
             (Q(1,10),4,Q(1),ETA+Q(1,10000),0),(Q(1,10),4,Q(1),0,ETA+Q(1,10000))]
        for args in bad:
            with self.assertRaises(ArithmeticError):forward("ITER01-3",[Q(0),Q(0)],*args)
        with self.assertRaises(ArithmeticError):slope("ITER01-3",Q(1,10),4,Q(2),0)
        with self.assertRaises(ArithmeticError):inverse("ITER01-3",-Q(1),Q(1,10),4,Q(2),0,0)
        t=estimate('ITER01-3',[Q(1,1000),0],ETA,Q(1,10),6,Q(1))
        self.assertEqual(Q(t["RMS_lo"]),0)
        with self.assertRaises(ArithmeticError):estimate('ITER01-3',[0,0],Q(0),Q(1,10),6,Q(1),Q(1,10))
