"""R13 exact identities. Run with Python 3 and SymPy, without -O.

These checks concern coefficients, radial integrals and differential
identities only. They do not certify remainder bounds or an exact solution.
"""
import sympy as sp
from sympy import I, pi, log, exp, Rational as Q

if not __debug__:
    raise RuntimeError("Please enable Python assertions.")

R, r, t, y, m = sp.symbols("R r tau y m", positive=True)
k, c, alpha = sp.symbols("k c alpha", real=True)
B5 = sp.Symbol("B5", complex=True)
checks = []


def check(name, lhs, rhs=0):
    err = sp.simplify(sp.expand(sp.expand_log(lhs - rhs)))
    assert not err.has(sp.Float), (name, "unexpected floating-point value")
    assert err == 0, (name, err)
    checks.append(name)
    print("ok", name)


def lap(f, x):
    return f.diff(x, 2) + 2 * f.diff(x) / x


def physical(f):
    return -I * f.diff(t) + lap(f, r)


def similarity(f):
    return lap(f, y) + I * (y * f.diff(y) - 5 * f) / 2


def at_scale(f):
    return f.subs(y, r / sp.sqrt(t))


# Normalization and the two bubble directions.
W = 1 / sp.sqrt(1 + R**2)
B = 2 * W / 3 * (R**2/4 - R*sp.atan(R) + log(1+R**2) + sp.atan(R)/R - 1)
check("bubble equation", lap(W, R), -3*W**5)
mass4 = 4*pi*sp.integrate(R**2*W**4, (R, 0, sp.oo))
check("quartic concentration mass", mass4, pi**2)
lap_sq = 4*pi*sp.integrate(R**2 * sp.simplify(lap(W, R))**2, (R, 0, sp.oo))
check("squared Laplacian norm", lap_sq, 45*pi**2/64)
check("Laplacian norm", sp.sqrt(lap_sq), 3*sp.sqrt(5)*pi/8)
check("imaginary direction B", -lap(B, R)-3*W**4*B, 2*(W/2+R*W.diff(R))/3)
check("B offset", sp.limit(B-R/6, R, sp.oo), -pi/3)
check("B drift", sp.limit(B-R*B.diff(R), R, sp.oo), -pi/3)
b1 = m*(3*k-7)/2
A_tail = (log(R)+k)/R
C_tail = R*(3*m*log(R)/2+b1)
check("A tail source", -lap(A_tail, R), R**(-3))
check("C3 tail source", -lap(C_tail, R), m*(2*R*A_tail.diff(R)-A_tail+1/(2*R)))

# Leading physical field, lower-order corrections, and the remote phase.
check("free leading pair", physical(t/r+I*r/2))
check("quadratic pair", physical(c*t+I*c*r**2/6))
check("quartic triple", physical(-I*pi*t**2+pi*t*r**2/3+I*pi*r**4/60))
rho = sp.Function("rho", real=True)(r)
wave = rho*exp(I*alpha*r)
rho1, rho2 = sp.symbols("rho1 rho2", real=True)
jets = {rho.diff(r): rho1, rho.diff(r, 2): rho2}
current = sp.im(sp.simplify(sp.conjugate(wave)*lap(wave, r)).xreplace(jets))
current = current.xreplace({val: key for key, val in jets.items()})
check("remote phase current", current, 2*alpha*(rho*rho.diff(r)+rho**2/r))
check("weighted phase current", rho**2*current, alpha*(rho**4).diff(r)/2+2*alpha*rho**4/r)

# Forced similarity equation and its integrating factor.
P = 1/y + 3*I*y/2 - y**3/4 - I*y**5/120
a = -3*m*P/2
G = m*(-y**(-3)-2*I/y+2*y+I*y**3/4-y**5/80)
check("P homogeneous", similarity(P))
check("G forcing", G, I*a-m*(y**(-2)+y**2/4)*(1/y+I*y/2))
check("logarithmic transport", physical(t**Q(5,2)*at_scale(a)*log(t)),
      -I*t**Q(3,2)*at_scale(a))
Phi = y**2/4
J = y**2*P**2
S = (1/y+12*I*y/5+43*y**3/20+161*I*y**5/300
     -109*y**7/1200-7*I*y**9/1200+y**11/4800)
check("S primitive", y**2*P*G, m*(S.diff(y)+I*y*S/2-32*I/5))
h = sp.Function("h")(y)
check("variation of constants", (J*exp(I*Phi)*h.diff(y)).diff(y),
      y**2*P*exp(I*Phi)*similarity(P*h))
F0 = sp.Function("F0")(y)
q0 = m*(S-32*I*exp(-I*Phi)*F0/5)/J
check("Fresnel primitive", (J*exp(I*Phi)*q0).diff(y).subs(F0.diff(y), exp(I*Phi)),
      y**2*P*G*exp(I*Phi))

# Inner and outer coefficient matching. The two b functions below are
# explicit truncations of the slow series, not the full forced solution.
u_minus = m*(log(y)+k)/y
u_plus = I*y*(3*m*log(y)/2+b1)
U5 = y**5*(I*m*log(y)/40+B5)
U3 = y**3*(3*m*log(y)/4+2*m/5-30*I*B5)
U1 = y*(-9*I*m*log(y)/2-103*I*m/20-180*B5)
U_minus = (-3*m*log(y)-233*m/30+120*I*B5)/y
b_in = u_minus+U5+U3+u_plus
b_out = u_minus+U5+U3+U1
inner_rhs = y*(-12*m*log(y)-(3*k+Q(3,10))*m+360*I*B5)
outer_rhs = (12*I*m*log(y)+(3*k+Q(213,10))*I*m+360*B5)/y
check("b_in residual", G-similarity(b_in), inner_rhs)
check("b_out residual", G-similarity(b_out), outer_rhs)
check("outer slow truncation", G-similarity(U5+U3+U1+U_minus), -4*m/y**3)
R3 = y**3*(-m*log(y)+m*(Q(67,10)-3*k)/12+30*I*B5)
check("inner cubic remainder", lap(R3, y), inner_rhs)
check("outer inverse tail", U_minus-u_minus,
      (-4*m*log(y)-m*(k+Q(233,30))+120*I*B5)/y)
theta = sp.Function("theta")(y)
b_app = theta*b_in+(1-theta)*b_out
jump = b_in-b_out
cut_terms = 2*theta.diff(y)*jump.diff(y)+(lap(theta, y)+I*y*theta.diff(y)/2)*jump
check("transition commutator", G-similarity(b_app),
      theta*inner_rhs+(1-theta)*outer_rhs-cut_terms)

# Physical outer expansion and cancellation against the local cubic.
w5 = r**5*(I*m*log(r)/40+B5)
H3 = -I*lap(w5, r)+m*r**3/8
Q1 = -I*(lap(H3, r)+m*r/4)/2
check("U5 physical match", t**Q(5,2)*at_scale(U5+I*m*y**5*log(t)/80), w5)
check("U3 physical match", t**Q(5,2)*at_scale(U3+3*m*y**3*log(t)/8), t*H3)
check("U1 physical match", t**Q(5,2)*at_scale(U1-9*I*m*y*log(t)/4), t**2*Q1)
check("Q leading coefficient", Q1, r*(-9*I*m*log(r)/2-103*I*m/20-180*B5))
check("outer Laplacian", lap(Q1, r), (-9*I*m*log(r)-119*I*m/5-360*B5)/r)
check("transition matching", I*t**4*C_tail.subs(R, r/t**2)-t**2*Q1,
      t**Q(5,2)*at_scale(u_plus-U1))
M = m*t**3*(log(r/t**2)+k)/r
check("inner inverse tail", t**Q(5,2)*at_scale(u_minus-3*m*log(t)/(2*y)), M)
check("outer inverse match", M+t**Q(5,2)*at_scale(U_minus-u_minus),
      t**3*(-3*m*log(r)-233*m/30+120*I*B5)/r)
# N=tau^(5/2) Z_o(y). We use the verified b_out forcing and scaling.
f = sp.Function("f")(y)
check("physical scaling", physical(t**Q(5,2)*at_scale(f)), t**Q(3,2)*at_scale(similarity(f)))
linear_MN = physical(M)+t**Q(3,2)*at_scale(outer_rhs)
check("linear M plus N", linear_MN,
      -m*t**3/r**3+t**2*(9*I*m*log(r)+233*I*m/10+360*B5)/r)
check("outer singular cancellation", linear_MN+t**2*lap(Q1, r),
      -m*(t**3/r**3+I*t**2/(2*r)))
pair = t/r+I*r/2
cubic = pair*sp.conjugate(pair)*pair
check("leading cubic expansion", cubic,
      I*r**3/8+t*r/4+I*t**2/(2*r)+t**3/r**3)
check("physical cancellation", linear_MN+t**2*lap(Q1, r)+m*(cubic-I*r**3/8-t*r/4))

print(f"Passed {len(checks)} exact checks.")
