"""Build the four differential rows over Q and project their determinant."""
import sympy as S
c,w=S.symbols('c w')
u0,u1,u2,v0,v1,v2,p0,p1,p2=S.symbols('u0 u1 u2 v0 v1 v2 p0 p1 p2')
U=u0+u1*w+u2*w*w
V=v0+v1*w+v2*w*w
P=p0+p1*w+p2*w*w
M=S.Matrix([[-53*w,278*w,19*c-78*w*w,45*U],[58*w,-103*w,-14*c+18*w*w,45*V],
 [90,-90,0,0],[0,0,0,-30*w]])
B=[S.Matrix([[13*w,-40*w,-2*c+21*w*w,P]])]
for j in range(3):
    B.append(((-45*(c+w*w)*B[-1].diff(w)+B[-1]*M)/3).applyfunc(S.expand))
matrix=S.Matrix.vstack(*B)
f=S.Poly(matrix.det(method='berkowitz').expand(),w)
assert f.degree()==12
print(S.factor(f.nth(12)))
print('minor',S.factor(matrix[:3,:3].det()))
# No division by an unknown coefficient. Factor out powers of nonzero c.
V6=S.Matrix([u0,v0,p0,c*u2,c*v2,c*p2])
A=S.Matrix([[225,-630,-17,0,0,-15],
 [588930,1007715,70664,-529830,1551645,-33375],
 [1161989,3256354,264703,-3751041,18421734,-307683],
 [63396,-177039,-73806,-2279402,12882293,-248943]])
for j,k in enumerate([12261780000,9720000,4860000,9720000]):
    assert S.expand(f.nth(2*j)-k*c**(5-j)*(A*V6)[j])==0
print('normalized coefficients of 1,w^2,w^4,w^6:',A)
basis=S.Matrix([[4,1,-15,8,2,35],[11,5,-30,36,6,-11]]).T
assert A*basis==S.zeros(4,2) and basis.rank()==2
assert S.Matrix([[-4,16,0,-3,12,0]])*basis==S.zeros(1,2)
print('kernel vectors',basis.T)
assert A[:,:4].det()%11==8
print('first minor modulo 11 = 8')
print('PASS determinant, first four even coefficients, rank and annihilator')
