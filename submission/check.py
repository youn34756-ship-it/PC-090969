"""Exact arithmetic for the comparison pyramid and the cubic slack."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Assertions are required")
p = [(35,0),(33,6),(28,11),(0,25)]
assert all(x >= 0 and y >= 0 and x+2*y<=50 for x,y in p)
# Reflect the quadrant, omitting duplicate vertices.
p += [(-x,y) for x,y in p[-2::-1]]
p += [(x,-y) for x,y in p[-2:0:-1]]
def det(u,v):
    return u[0]*v[1]-u[1]*v[0]
def sub(u,v):
    return u[0]-v[0],u[1]-v[1]
work = area = Q(0)
for u,v in zip(p,p[1:]+p[:1]):
    z = sub(v,u)
    assert all(det(z,sub(w,u))>=0 for w in p)
    assert det(u,v)>0
    work += Q(z[0]**2+z[1]**2,det(u,v))
    area += Q(det(u,v),1250)
cost = 30*work/area
assert cost == Q(1260500,20111) < 63
print("Area",area,"work",work,"pyramid quotient",cost)
# 63*(x-c)^2*(x+2c) = 63*x^3 - 189*c^2*x + 126*c^3
c = Q(63,100)
assert 189*c*c >= 75 and 126*c**3 <= 32
assert 32*Q(186,100)<60
print("Distance comparison margin at least",60-32*Q(186,100),"in the reduced polynomial")
