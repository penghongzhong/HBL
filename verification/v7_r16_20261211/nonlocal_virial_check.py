#!/usr/bin/env python3
"""Exact algebra/integral certificate for R16 localized Hartree virial.

SymPy checks formulas and rational bounds. The multidimensional integration by
parts, HLS inequality, and extension to energy spaces are paper proofs,
NOT computer/Lean certificates. All equalities use exact symbolic values.
"""
import sympy as s
from sympy import Rational as Q

x, m, r, u = s.symbols('x M r u', positive=True)
a,b,ap,bp,h,k = s.symbols('a b a_prime b_prime h k', real=True)
checks=[]
def check(name, f):
    expr=s.factor(s.together(f))
    if expr != 0: raise AssertionError((name, expr))
    checks.append(name)
    print('ok:',name)

# Variation of rho=|u|^4 in one real spatial direction.
rho=(a*a+b*b)**2
check('quartic density derivative', s.diff(rho,a)*ap+s.diff(rho,b)*bp - 4*(a*a+b*b)*(a*ap+b*bp))
check('Hartree derivative scalar identity', (a*a+b*b)*(a*ap+b*bp) - (s.diff(rho,a)*ap+s.diff(rho,b)*bp)/4)

chi=(1+r*r/m**2)**(-2)
radial_der=s.diff(chi,r)
divX=3*chi+r*radial_der
q=r*r/m**2
check('cutoff radial derivative',radial_der+4*r/m**2*(1+q)**(-3))
check('localized vector-field divergence',divX-(3*chi-4*q/(1+q)**3))
check('local virial defect polynomial',3-divX-q*(10+9*q+3*q*q)/(1+q)**3)
check('quadratic defect majorant',10*q-(3-divX)-q*q*(21+27*q+10*q*q)/(1+q)**3)
check('cutoff distance to unity',1-chi-q*(2+q)/(1+q)**2)
check('radial Jacobian eigenvalue',chi+r*radial_der-((1-3*q)/(1+q)**3))
check('unit Jacobian deficit',1-(chi+r*radial_der)-(1-chi+4*q/(1+q)**3))

W6=(1+r*r)**(-3)
I0=s.simplify(4*s.pi*s.integrate(r*r*W6,(r,0,s.oo)))
I2=s.simplify(4*s.pi*s.integrate(r**4*W6,(r,0,s.oo)))
check('ground W6 integral',I0-s.pi**2/4)
check('ground second moment W6',I2-3*s.pi**2/4)
check('ground total nonlinear virial',3*I0-3*s.pi**2/4)
kap=3/s.pi**2
J0=s.pi**2*I0
J2=2*s.pi**2*I2
check('ground interaction J0',J0-s.pi**4/4)
check('ground weighted interaction J2',J2-3*s.pi**4/2)
check('generic J2 error coefficient',Q(11,4)*kap*J2-99*s.pi**2/8)
check('sharp ground error coefficient',10*I2-15*s.pi**2/2)
check('ground asymptotic integrand',s.limit(m*m*(3-divX),m,s.oo)-10*r*r)

V1=s.simplify(4*s.pi*s.integrate(divX.subs(m,1)*r*r*W6,(r,0,s.oo)))
check('unit-radius nonlinear virial exact',V1-9*s.pi**2/64)
check('unit-radius localization defect',3*I0-V1-39*s.pi**2/64)

# Two equivalent elementary normalizations of the interaction variation.
scalar= (a*a+b*b)*(a*ap+b*bp)
check('complex-real first variation', scalar - (s.diff(rho,a)*ap+s.diff(rho,b)*bp)/4)
# Polarization of the actual nonlocal eight-factor energy: two-point Hessian.
eps=s.symbols('eps',real=True)
c,d,A,B,C,D=s.symbols('c d A B C D',real=True)
rho_x=((a+eps*c)**2+(b+eps*d)**2)**2
rho_y=((A+eps*C)**2+(B+eps*D)**2)**2
Sx=(a*a+b*b)*(a*c+b*d)
Sy=(A*A+B*B)*(A*C+B*D)
Tx=2*(a*c+b*d)**2+(a*a+b*b)*(c*c+d*d)
Ty=2*(A*C+B*D)**2+(A*A+B*B)*(C*C+D*D)
check('two-point Hartree second variation',
    s.diff(rho_x*rho_y,eps,2).subs(eps,0)/8
    - ((Tx*(A*A+B*B)**2 + Ty*(a*a+b*b)**2)/2 + 4*Sx*Sy))

print('R16 algebra and integrals: PASS',len(checks),'exact checks')
print('No PDE existence or Lean kernel verification is claimed.')