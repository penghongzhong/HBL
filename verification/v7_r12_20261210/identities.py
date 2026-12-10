"""Local algebra checks for R12. No norm or existence claim."""
import sympy as sy
R,r,t,L,y,m,c=sy.symbols("R r tau L y m c",positive=True)
I,pi,log=sy.I,sy.pi,sy.log
def lap(f,x):
    return f.diff(x,2)+2*f.diff(x)/x
def flow(f):
    return -I*f.diff(t)+lap(f,r)
def check(name,f):
    z=sy.simplify(sy.expand(f))
    assert z==0,(name,z)
    print("ok",name)
W=(1+R**2)**(-sy.S.Half)
B=2*W/3*(R**2/4 - R*sy.atan(R)+log(1+R**2)+sy.atan(R)/R-1)
check("ground equation",lap(W,R)+3*W**5)
check("Hminus B",-lap(B,R)-3*W**4*B-2*(W/2+R*W.diff(R))/3)
check("B offset",sy.limit(B-R/6,R,sy.oo)+pi/3)
check("B drift constant",sy.limit(B-R*B.diff(R),R,sy.oo)+pi/3)
check("free pair",flow(t/r+I*r/2))
check("quadratic",flow(c*t+I*c*r**2/6))
check("quartic",flow(-I*pi*t**2+pi*t*r**2/3+I*pi*r**4/60))
def drift(f):
    return 2*L**sy.Rational(3,2)*(-L*f.diff(L)+R*f.diff(R)+f/2)
E2=pi*L**3*R**2/3
Y4=pi*L**sy.Rational(9,2)*R**4/60
check("quartic real",lap(E2,R)-2*pi*L**3)
check("quartic imaginary",drift(E2)+lap(Y4,R))
check("quartic transport",drift(Y4))
check("C3 leading sign",-lap(3*m/2*R*log(R),R)+3*m*log(R)/R+9*m/(2*R))
F5=m*r**5*log(r)/40
check("fifth Laplacian",lap(F5,r)-m*r**3*(30*log(r)+11)/40)
check("fifth bi-Laplacian",lap(lap(F5,r),r)-m*r*(360*log(r)+342)/40)
poly=t**3/r+3*I*t**2*r/2-t*r**3/4-I*r**5/120
check("log transport polynomial",flow(poly))
check("leading logarithm at matching scale",
      sy.diff(sy.expand_log((m*t**3*log(r/t**2)/r
        +sy.Function("theta")(y)*3*I*m*t**2*r*log(r/t**2)/2+t*lap(F5,r)
        +I*F5-(1-sy.Function("theta")(y))*I*t**2*lap(lap(F5,r),r)/2
        +3*m*log(t)*poly/2).subs(r,sy.sqrt(t)*y)/t**sy.Rational(5,2),force=True),t))
