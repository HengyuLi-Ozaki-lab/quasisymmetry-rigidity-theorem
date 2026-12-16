"""Sharpness, radius, zero cases and operator checks for the non-truncated tube law."""
from fractions import Fraction as F
from math import comb
import unittest
import numpy as np
from numpy.polynomial.legendre import leggauss
from tube import (IDX,rows,support,query,eigen,gram_inv,inverse_entry,minimizer_gram,power_bound,
                  positive_root,rank_zero,read,SOURCE,I)


def eval_cauchy(k,d):
    C=[[F(1,k+i+j+1) for i in range(d+1)] for j in range(d+1)]
    T=[[inverse_entry(k,i,j,d) for i in range(d+1)] for j in range(d+1)]
    return C,T


class Tube(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data=rows("ITER01-3")

    def test_gram_inverse(self):
        for m in range(4):
            for d in range(12):
                C,T=eval_cauchy(m,d)
                for i,t in enumerate(T):
                    for j,c in enumerate(C):self.assertEqual(sum(u*v for u,v in zip(c,t)),int(i==j))
        # No cross-channel term. m=0 weight 1/2, m!=0 weight 1/4.
        M=gram_inv(4,F(1))
        self.assertEqual(M[0][0],8)
        self.assertEqual(M[8][8],16)
        self.assertEqual(M[8][9],0)
        self.assertEqual(M[3][0],-12)

    def test_analytic_upper_construction(self):
        r=F(1,10);L=F(1,5)
        for k in (2,3):
            for n in (0,1,3,7,12,32):
                C,T=eval_cauchy(k,n)
                v=[a/T[0][0] for a in T[0]]
                self.assertEqual(v[0],1)
                norm=sum(a*sum(x*y for x,y in zip(c,v)) for c,a in zip(C,v))
                self.assertEqual(norm,F(1,(k+1)*comb(n+k+1,k+1)**2))
                # Explicit exponential majorant on the analytic disk.
                price=sum(abs(x)*(L/r)**(2*j) for j,x in enumerate(v))
                self.assertLessEqual(price,2**(k+1)*((1+2*(L/r)**2)*4)**n)

    def test_direction_and_failure_states(self):
        h=read(SOURCE)["ITER01-3"]
        self.assertTrue(rank_zero(h,[6,7,8]))
        self.assertFalse(rank_zero(h,[3,6,7]))
        c=support(self.data,[F(3,5),F(-4,5)],0,4,F(".1"))
        self.assertGreater(c[0],0);self.assertGreater(c[1],0)
        self.assertEqual(support(self.data,[F(0),F(0)],0,5,F(".1")),(0,0))
        for p in (4,8):
            self.assertEqual(F(query(self.data,[F(1),F(0)],F(1000),F(".1"),p,F(10))["RMS_lo"]),0)
        for z in [(-1,F(".1"),5,1),(0,F(0),4,1),(0,F(".1"),2,1),(0,F(".1"),6,-1)]:
            with self.assertRaises(ArithmeticError):query(self.data,[F(1),F(0)],*z)
        with self.assertRaises(ArithmeticError):query(self.data,[F(1),F(0)],0,F(".1"),5,1,F(".1"))

    def test_small_angle_and_bound(self):
        # Perpendicular to the b2 row up to available precision.
        d=[F("32.7813833597565459"),-F("22.9925739193356311")]
        R=F(1,10)
        s1,s2=support(self.data,d,F(0),4,R)
        self.assertLess(s1,F("1e-14"))
        self.assertGreater(s2,1)
        for p in (4,5,6,8):
            for r in (R,R/3,R/19):
                v,T,_=minimizer_gram(self.data[0],gram_inv(p,r))
                price=sum(T[i][j].a*d[i]*d[j] if d[i]*d[j]>=0 else T[i][j].b*d[i]*d[j]
                          for i in range(2) for j in range(2))
                a,b=support(self.data,d,F(0),p,R)
                self.assertLessEqual(max(a*r**2,b*r**3)**2,price)
                self.assertGreater(v.a,0)

    def test_power_optimum_and_unresolved(self):
        for k in (2,3):
            for p in (5,7,11):
                t=positive_root(F(1,23),p-k)
                self.assertLessEqual(t**(p-k),F(1,23))
                self.assertGreater((t+F(1,10**30))**(p-k),F(1,23))
                a,r=power_bound(F(1,10**15),k,F(".1"),p,F(1))
                b,s=power_bound(F(1,10**15)/2**(p-k),k,F(".1"),p,F(1))
                self.assertGreater(a,0)
                self.assertAlmostEqual(float(b/a),2**(-p-1),places=14)
                self.assertAlmostEqual(float(s/r),.5,places=14)
        self.assertEqual(power_bound(F(1),2,F(".1"),5,F(0)),(F(".01"),F(".1")))

    def test_compact_cutoff_scaling_and_missing_annulus(self):
        # Unit C-infinity bump constant on [0,1/2], zero beyond 1. Evaluate on its own support.
        a,w=leggauss(64);u=.5*(1+a)
        def cut(v):
            if v<=.5:return 1.
            if v>=1:return 0.
            return np.exp(-1/(1-v))/(np.exp(-1/(1-v))+np.exp(-1/(v-.5)))
        h=np.array([cut(v) for v in u])
        for k in (2,3):
            p=6
            def tube(r):
                A=r**(p-k)
                z=A*(r*u)**k*h
                return np.sqrt(np.dot(w*u,z**2))*r
            self.assertAlmostEqual(tube(.01)/tube(.02),2**(-p-1),places=15)
            self.assertTrue(all(cut(v/.01)==0 for v in [.02,.04,.1,.2]))

    def test_angular_normalization(self):
        t=np.arange(48)*2*np.pi/48
        a,b=np.meshgrid(t,t,indexing="ij")
        for m in [-3,-2,-1,0,1,2,3]:
            z=(np.sin(-m*a)*np.sin(3*b) if m<0 else np.cos(m*a)*np.cos(3*b))
            self.assertAlmostEqual(float(np.mean(z*z)),.25 if m else .5,places=14)
