"""R14 local algebra and exponent checks in exact arithmetic.

Run with Python 3 and SymPy. The differential checks treat a radial
complex field as two arbitrary real functions. The fluxes are retained
before integration by parts. Analytic estimates, limits, spectral theory
and existence require the separate paper arguments.
"""
import sympy as sp
from sympy import Rational as Q

checks = []


def check(label, lhs, rhs=0):
    err = sp.cancel(sp.expand(lhs - rhs))
    if err.has(sp.Float) or err != 0:
        raise AssertionError((label, err))
    checks.append(label)
    print("ok", label)


def pos(label, *values):
    if not all((v := sp.sympify(x)).is_positive and not v.has(sp.Float) for x in values):
        raise AssertionError((label, values))
    checks.append(label)
    print("ok", label, *values)


r, s, K, x = sp.symbols("r s K x", positive=True)
beta, k, a0 = Q(2, 3), Q(3, 2), Q(11, 36)
c0, b = beta - Q(1, 2), beta/s
t = 1/(1 + r**2/(K**2*s))
chi = t**2
d = 4*t - 4
v = r*chi
w = r**2*chi
check("weight logarithmic radial variation", r*chi.diff(r), d*chi)
check("weight logarithmic time variation", s*chi.diff(s), -d*chi/2)
check("velocity derivative", v.diff(r), chi*(1+d))
check("moving second moment derivative", w.diff(r), (2+d)*v)
check("velocity square", v**2, w*chi)
check("second derivative bound identity", v.diff(r, 2)*K**2*s, 12*r*chi*t*(1-2*t))
check("moment integral after scaling", sp.integrate(x**2/(1+x**2)**2, (x, 0, sp.oo)), sp.pi/4)

# Vectors are real and imaginary parts. Rot is multiplication by i.
Rot = sp.Matrix(((0, -1), (1, 0)))
f = sp.Matrix([sp.Function(name)(r) for name in ("f1", "f2")])
D = sp.Matrix([sp.Function(name)(r) for name in ("D1", "D2")])
u = sp.Matrix([sp.Function(name)(r) for name in ("ur", "ui")])
ur, urr = u.diff(r), u.diff(r, 2)
Au = v*ur + v.diff(r)*u/2
Lu = r*ur - u/2
A3 = chi*r*(u/r).diff(r) + (3*chi+r*chi.diff(r))*u/(2*r)
L3 = r*(u/r).diff(r)+u/(2*r)
for i in range(2):
    check("radial velocity conjugation " + str(i), r*A3[i], Au[i])
    check("radial dilation conjugation " + str(i), r*L3[i], Lu[i])
    check("radial Laplacian conjugation " + str(i),
          r*((u[i]/r).diff(r, 2)+2*(u[i]/r).diff(r)/r), urr[i])
check("kinetic radial boundary", r**2*(u/r).diff(r).dot((u/r).diff(r)),
      ur.dot(ur)-(u.dot(u)/r).diff(r))
Fkin = (u.dot(ur)-r*ur.dot(ur))/2
Fvir = v*ur.dot(ur)/2 + v.diff(r)*ur.dot(u)/2 - v.diff(r, 2)*u.dot(u)/4
check("dilation kinetic boundary", -urr.dot(Lu), Fkin.diff(r))
check("localized radial virial boundary", urr.dot(Au),
      Fvir.diff(r) - v.diff(r)*ur.dot(ur) + v.diff(r, 3)*u.dot(u)/4)

# Use abstract scalar weights for local flux checks to keep the
# expressions small. The weight identities above implement the chain rule.
V = sp.Function("v")(r)
W2 = sp.Function("w")(r)
Vs, Ws = sp.symbols("vs ws", real=True)
A = V*ur + V.diff(r)*u/2
G = -urr-D
us = -Rot*(G+f)-b*Lu
pot, QVs = sp.symbols("potential QVs", real=True)
E = ur.dot(ur)/2 - pot
P = -V*ur.dot(Rot*u)/2
J = W2*u.dot(u)/2
Et = ur.dot(us.diff(r))-D.dot(us)-QVs
Pt = -Vs*ur.dot(Rot*u)/2 - V*(us.diff(r).dot(Rot*u)+ur.dot(Rot*us))/2
Jt = Ws*u.dot(u)/2 + W2*u.dot(us)
FE = ur.dot(us)-b*Fkin
FP = -V*us.dot(Rot*u)/2
FJ = -W2*ur.dot(Rot*u)-b*r*W2*u.dot(u)/2
check("kinetic and potential chain rule with flux", Et,
      b*D.dot(Lu)-G.dot(Rot*f)-QVs+FE.diff(r))
check("momentum chain rule with flux", Pt,
      -(G+f).dot(A)-(Vs+b*(V+r*V.diff(r)))*ur.dot(Rot*u)/2+FP.diff(r))
check("second moment chain rule with flux", Jt,
      W2.diff(r)*ur.dot(Rot*u)+W2*u.dot(Rot*(D-f))
      +(Ws+b*(2*W2+r*W2.diff(r)))*u.dot(u)/2+FJ.diff(r))
FV = V*ur.dot(ur)/2+V.diff(r)*ur.dot(u)/2-V.diff(r, 2)*u.dot(u)/4
total = s*Et + k*E - beta*Pt + beta*(1-k)*P/s + a0*Jt/s + a0*(k-2)*J/s**2
flux = s*FE-beta*(FP+FV)+a0*FJ/s
expected = ((k+2*beta*V.diff(r))*ur.dot(ur)/2-k*pot
            -beta*D.dot(A-Lu)-beta*V.diff(r, 3)*u.dot(u)/4
            -s*QVs-s*G.dot(Rot*f)+beta*f.dot(A)+a0*W2*u.dot(Rot*(D-f))/s
            +(beta*(1-k)*V-beta*(s*Vs+beta*(V+r*V.diff(r)))
              -2*a0*W2.diff(r))*(-ur.dot(Rot*u)/2)/s
            +a0*((k-2)*W2+s*Ws+beta*(2*W2+r*W2.diff(r)))*u.dot(u)/(2*s**2))
check("full weighted derivative including all source signs and fluxes",
      total-flux.diff(r), expected)

# Compute all coefficients in the unintegrated quadratic form.
e = k+Q(4,3)*x**2*(4*x-3)
j = k+Q(2,3)*x
p = Q(4,9)-Q(26,9)*x
check("kinetic coefficient", k+2*beta*v.diff(r), e.subs(x,t))
check("moment coefficient", (k-2)*w+s*w.diff(s)+beta*(2*w+r*w.diff(r)), j.subs(x,t)*w)
check("current coefficient", beta*(1-k)*v-beta*(s*v.diff(s)+beta*(v+r*v.diff(r)))
      -2*a0*w.diff(r), p.subs(x,t)*v)
check("core potential coefficient", e.subs(x,1), k+2*beta)
check("base determinant lower bound", 4*a0-beta**2, Q(7,9))
det = sp.expand(4*a0*e*j-x**2*p**2)
bern = [sum(det.coeff(x,i)*sp.binomial(n,i)/sp.binomial(4,i) for i in range(n+1))
        for n in range(5)]
check("weighted determinant", det,
      -4*x**4+Q(736,81)*x**3-Q(610,81)*x**2+Q(11,9)*x+Q(11,4))
check("Bernstein conversion", det,
      sum(bern[n]*sp.binomial(4,n)*x**n*(1-x)**(4-n) for n in range(5)))
pos("Bernstein coefficients", *bern)
# Explicit simultaneous bound by determinant/trace for each 2 by 2 matrix.
pos("base and derivative determinant margins",
    Q(7,9)/4 - Q(1,10)*(1+a0),
    min(bern)/4-Q(1,10)*(k+2*beta+a0*(k+Q(2,3))))

# Radial resonant tails and the exact exponents of coupling terms.
ground = 1/sp.sqrt(1+r**2)
U1 = r*(ground/2+r*ground.diff(r))
U2 = r*ground
check("real radial zero-mode tail", sp.limit(U1,r,sp.oo), -Q(1,2))
check("imaginary radial zero-mode tail", sp.limit(U2,r,sp.oo), 1)
check("real radial zero-mode derivative", U1.diff(r), (1-5*r**2)/(2*(1+r**2)**Q(5,2)))
check("imaginary radial zero-mode derivative", U2.diff(r), (1+r**2)**(-Q(3,2)))
# M ~ s^(1/2), U ~ s^(2/3), |z| <= s^(1/4) d, d <= B/s.
pos("decay margins for mixed and pure neutral pairings",
    Q(1,3)-Q(1,4), Q(2,3)-Q(1,2))
pos("decay margins for weighted bubble tails",
    Q(1,2)-Q(1,4), Q(3,4)-Q(1,2))
pos("decay margins for cubic error, inner momentum and kinetic exchange",
    1-Q(3,4), 1-2*Q(1,8)-Q(1,4), 1-Q(1,2))
check("moment scaling for a neutral mode", 3*Q(1,2)-2, -Q(1,2))
check("momentum source scaling", Q(3,2)*Q(1,2)+Q(1,4), 1)
check("near-field and far-field dyadic rescaling", 2*3-8*Q(1,2)-2)

# Endpoint, shooting, and the high-frequency integration.
m1, eta, n = Q(33,32), Q(1,64), 128
m2, az = m1-eta/2, m1-Q(1,4)
check("zero-mode exponent", az, Q(25,32))
check("high frequency exponent", m2, Q(131,128))
check("physical Laplacian correction exponent", az-beta, Q(11,96))
check("static forcing margin", Q(25,12)-(1+m1), Q(5,96))
pos("shooting forcing margins",
    1+az-Q(5,4), beta+az-Q(5,4), 2*az-Q(5,4), Q(5,4)-m1)
check("mixed smoothing margin (endpoint equality)", Q(5,4)+az, 1+m1)
pos("high frequency margins", 2*m2-1-m1, eta*(n-Q(1,2))+az-1-m1,
    m2-beta, 2*m1-k)
check("first energy integral", sp.integrate(x**(k-1-2*m1), (x,s,sp.oo)),
      s**(k-2*m1)/(2*m1-k))
check("second energy integral", sp.integrate(x**(2*beta-1-2*m2),(x,s,sp.oo)),
      s**(2*beta-2*m2)/(2*m2-2*beta))
check("second energy error integral", sp.integrate(x**(2*beta-1-2*m2-eta/2),(x,s,sp.oo)),
      s**(2*beta-2*m2-eta/2)/(2*m2-2*beta+eta/2))
check("resolvent tail integral",
      sp.integrate(x**(-2*n), (x,s**eta,sp.oo)), s**(eta*(1-2*n))/(2*n-1))
check("moving lower frequency threshold", eta-2*m1, -2*m2)
print(f"Passed {len(checks)} exact checks.")
