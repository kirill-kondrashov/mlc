// Newton continuation for the finite experiment in impression_pairs.py.
// All angles supplied modulo 2*pi, one centre phase per doubling.
#include <cmath>
using R = long double;
template<typename T> struct Complex {
    using C = Complex<T>;
    T x,y;
    C operator+(C b) const {return {x+b.x,y+b.y};}
    C operator-(C b) const {return {x-b.x,y-b.y};}
    C operator*(T t) const {return {x*t,y*t};}
    C operator*(C b) const {return {x*b.x-y*b.y,x*b.y+y*b.x};}
    T norm() const {return x*x+y*y;}
    C operator/(C b) const {return (*this * C{b.x,-b.y})*(1/b.norm());}
};

// potential = 2^(-depth), offset in units of h_q. Each full octave
// takes the orbit target modulus from exp(24) down to exp(12).
template<typename T> static int ray(int q, R depth, R offset, const R *phase, int steps, R *out) {
    using C = Complex<T>;
    C c{};
    int last = int(ceill(depth+log2l(12.L)));
    for(int n=0;n<=last;++n) {
        R angle=phase[n]+ldexpl(offset,n-q);
        C unit{cosl(angle),sinl(angle)};
        R end=n==last ? exp2l(n-depth) : 12;
        if(!n){c=unit*expl(12.L);continue;}
        for(int i=1;i<=steps;++i) {
            R s=24-12.L*i/steps;
            if(s<end) s=end;
            C target=unit*expl(s);
            bool ok=false;
            for(int j=0;j<20;++j) {
                C z=c,d{1,0};
                for(int l=0;l<n;++l) {
                    d=(z*d)*2+C{1,0};
                    z=z*z+c;
                }
                C err=z-target;
                if(err.norm() < 1e-18L * target.norm()) {ok=true;break;}
                C change=err/d;
                if(!(change.norm()<1e12L)) return n;
                c=c-change;
            }
            if(!ok) return n;
            if(s==end) break;
        }
    }
    out[0]=c.x; out[1]=c.y;
    return 0;
}
extern "C" int batch(int q,int count,const R *depth,const R *offset,
                     const R *phase,int steps,R *out) {
    int failures=0;
    #pragma omp parallel for schedule(dynamic,8) reduction(+:failures)
    for(int i=0;i<count;++i) {
        int failure=ray<R>(q,depth[i],offset[i],phase,steps,out+2*i);
        if(failure) failure=ray<__float128>(q,depth[i],offset[i],phase,steps,out+2*i);
        if(failure){++failures;out[2*i]=NAN;out[2*i+1]=failure;}
    }
    return failures;
}
