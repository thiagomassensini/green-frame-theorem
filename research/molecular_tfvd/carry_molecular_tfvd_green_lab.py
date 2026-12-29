#!/usr/bin/env python3
"""Standalone test of the molecular-port / vertical TFVD / projective Green bridge.

No imported native camera implementation: C2 historical and selected b>=3
fibers are instantiated explicitly. Seed is separate. Complex numbers package
two real quadratures; no RH, global positivity or raw material recovery claim.
Requires mpmath. Run: python carry_molecular_tfvd_green_lab.py
"""
import argparse, json
import mpmath as mp

def scalar(x):
    return mp.nstr(x, 15)

def norm2(xs):
    return mp.fsum(abs(x)**2 for x in xs)

def rel(a,b):
    return abs(a-b)/max(abs(a),abs(b),mp.mpf('1e-90'))

def sample(c,r,a):
    # Independent, cancellation-free evaluation:
    # (1-X)^a+(1+X)^a-2 = 2(expm1(A) cosh(B) + 2 sinh(B/2)^2).
    X=mp.mpf(r)/c
    A=a*mp.log1p(-X*X)/2
    B=a*mp.atanh(X)
    return 2*mp.power(c,a)*(mp.expm1(A)*mp.cosh(B)+2*mp.sinh(B/2)**2)/X

def modes(b,c,r,a,J):
    X=mp.mpf(r)/c
    amps=[2*mp.binomial(a,2*j)*mp.power(c,a)*X**(2*j-1) for j in range(1,J+1)]
    ratios=[mp.power(b,a-(2*j-1)) for j in range(1,J+1)]
    return amps,ratios

def modal_coefficients(amps,ratios,g0,q,b):
    read=[g0*A/(1-q*p) for A,p in zip(amps,ratios)]
    # rho_j conjugate(rho_l) depends only on j+l. Group once, then
    # every tail energy is a short single sum in the same coefficients.
    N=len(amps)
    group=[mp.mpf(0) for _ in range(2*N-1)]
    for j,A in enumerate(amps):
        group[2*j]+=abs(A)**2
        for l in range(j+1,N):
            group[j+l]+=2*mp.re(A*mp.conj(amps[l]))
    q0=abs(ratios[0])**2
    eratio=[q0*mp.power(b,-2*d) for d in range(2*N-1)]
    ecoef=[C/(1-p) for C,p in zip(group,eratio)]
    return read,ecoef,eratio

def modal_tail(read,ratios,q,ecoef,eratio,M):
    return (mp.fsum(A*(q*p)**M for A,p in zip(read,ratios)),
            mp.fsum(A*p**M for A,p in zip(ecoef,eratio)))

def mode_error(b,c,r,a,J):
    X=mp.mpf(r)/c
    theta=X**2*(1+abs(a)/(2*(J+1)))**2
    if theta>=1: return mp.inf
    A=2*mp.binomial(a,2*(J+1))*mp.power(c,a)*X**(2*(J+1)-1)
    rho=mp.power(b,a-(2*(J+1)-1))
    return abs(A)/(1-theta)/mp.sqrt(1-abs(rho)**2)

def tfvd(u,eta):
    # Direct transcription of RealCarryWeightedValve.lean.
    # B[0]=0; B[j]=eta^-1 u[j+1]-2u[j]+eta u[j-1] for 1<=j<L-1.
    # Exact Lean kernel: (n-j) eta^(n-j); equivalently the formal
    # kernel (l+1)eta^l multiplied by eta and delayed by one index.
    L=len(u)
    a,d=u[0],u[1]/eta-u[0]
    B=[mp.mpc(0)]+[u[j+1]/eta-2*u[j]+eta*u[j-1] for j in range(1,L-1)]
    R=[eta**n*(a+n*d) for n in range(L)]
    # Recurrence matching shifted causal convolution, not a second raw index.
    W=[mp.mpc(0),mp.mpc(0)]
    for n in range(2,L):
        W.append(2*eta*W[-1]-eta**2*W[-2]+eta*B[n-1])
    return a,d,B,W,R

def port_energy_scan(B,eta,h,d):
    """Infinite energy of synthesis from a finite-supported interior B.
    O(len(B)) arithmetic, no dense Gram and no reconstructed bulk.
    B[0]=0; omitted ports are zero only for this numerical comparison.
    """
    x=eta**2
    A=x/(1-x)**2
    C=x*(1+x)/(1-x)**3
    w=mp.mpc(0); v=mp.mpc(0)
    interior=mp.mpf(0); cross=mp.mpf(0)
    for j in range(1,len(B)):
        z=B[j]
        interior+=C*abs(z)**2+2*mp.re(mp.conj(z)*(C*w+A*v))
        cross+=2*mp.re(mp.conj(z)*eta**j*(A*h+(j*A+C)*d))
        v=eta*(v+w+z)
        w=eta*(w+z)
    ret=abs(h)**2/(1-x)+2*A*mp.re(mp.conj(h)*d)+C*abs(d)**2
    return interior,ret,cross


def audit(b,m,k0,r,t,y,J,L):
    if b==2:
        assert k0>=2 and r==1 and m%2
    else:
        assert k0>=1 and m%b and 1<=r<=b//2
    c=b**k0*m
    eta=1/mp.sqrt(b); q=mp.mpf(1)/b; X=mp.mpf(r)/c
    a=mp.mpc(mp.mpf(y)-mp.mpf('.5'),-t)
    u=[sample(c*b**n,r,a) for n in range(L)]
    g=[X*q**n for n in range(L)]
    v=[(1-x)*z for x,z in zip(g,u)]
    yg=[x/(1-x) for x in g]
    P=mp.fsum(x*z for x,z in zip(g,u))
    E=norm2(u); Ev=norm2(v)
    Pproj=mp.fsum(x*z for x,z in zip(yg,v))
    Eproj=mp.fsum(abs(z)**2/(1-x)**2 for z,x in zip(v,g))
    h,d,B,W,R=tfvd(u,eta)
    rec=[w+r_ for w,r_ in zip(W,R)]
    rec_err=mp.sqrt(norm2([x-z for x,z in zip(u,rec)])/E)
    ew,er=norm2(W),norm2(R)
    cross=2*mp.re(mp.fsum(mp.conj(w)*rr for w,rr in zip(W,R)))
    # Finite exact transfer of g to port coordinates; same index shift as tfvd().
    finite_B=mp.fsum(B[j]*g[j]*mp.fsum(l*(q*eta)**l for l in range(1,L-j)) for j in range(1,L-1))
    finite_R=h*mp.fsum(g[n]*eta**n for n in range(L))+d*mp.fsum(n*g[n]*eta**n for n in range(L))
    # Adapt Taylor order to the largest relative radius and clock frequency.
    while mode_error(b,c,r,a,J)>abs(u[0])*mp.mpf('1e-55'):
        J+=16
    alpha,rho=modes(b,c,r,a,J)
    rc,ec,ep=modal_coefficients(alpha,rho,X,q,b)
    Pi,Ei=modal_tail(rc,rho,q,ec,ep,0)
    eps=mode_error(b,c,r,a,J)
    read_bound=eps*X/mp.sqrt(1-q*q)
    energy_bound=2*mp.sqrt(max(Ei,0))*eps+eps**2
    # Geometric closure of vertical tails at multiple splits.
    cutoff_err=mp.mpf(0); cutoff_energy=mp.mpf(0)
    for M in (1,2,4,8,16,32):
        Pa,Ea=modal_tail(rc,rho,q,ec,ep,M)
        cutoff_err=max(cutoff_err,rel(mp.fsum(g[n]*u[n] for n in range(M))+Pa,Pi))
        cutoff_energy=max(cutoff_energy,rel(norm2(u[:M])+Ea,Ei))
    # Infinite port transfer: G^* g[j] = g[j]*eta*q/(1-eta*q)^2 for j>=1.
    # R^*g=(X/(1-eta*q), X*eta*q/(1-eta*q)^2).
    vq=eta*q
    Pport= X*(h/(1-vq)+d*vq/(1-vq)**2)+mp.fsum(B[j]*g[j]*vq/(1-vq)**2 for j in range(1,L-1))
    # Independent finite prefix comparison (no vertical tail/spectral expansion).
    ps=port_energy_scan(B,eta,h,d)
    return dict(b=b,m=m,k0=k0,r=r,t=t,y=y,J=J,L=L,
      infinite_port_energy_scan_relative_error=scalar(rel(Ei,mp.fsum(ps))),
      projective_readout_error=scalar(rel(P,Pproj)),
      projective_energy_error=scalar(rel(E,Eproj)),
      unweighted_projective_energy_loss=scalar((E-Ev)/E),
      tfvd_state_relative_error=scalar(rec_err),
      tfvd_energy_relative_error=scalar(rel(E,ew+er+cross)),
      tfvd_cross_over_E=scalar(cross/E),
      omitted_cross_relative_error=scalar(abs(cross)/E),
      tfvd_readout_relative_error=scalar(rel(P,finite_B+finite_R)),
      infinite_port_readout_relative_error=scalar(rel(Pi,Pport)),
      vertical_modal_readout_relative_error=scalar(rel(P,Pi)),
      vertical_modal_energy_relative_error=scalar(rel(E,Ei)),
      modal_readout_relative_tail_bound_estimate=scalar(read_bound/abs(Pi)),
      modal_energy_relative_tail_bound_estimate=scalar(energy_bound/Ei),
      cutoff_readout_error=scalar(cutoff_err),
      cutoff_energy_error=scalar(cutoff_energy),
      infinite_readout_re=scalar(mp.re(Pi)),infinite_readout_im=scalar(mp.im(Pi)),
      infinite_energy=scalar(Ei))

def generic_port_audit(b,L=64):
    # Deterministic non-Mellin ports, including both quadratures.
    eta=1/mp.sqrt(b)
    h=mp.mpc(2,3)/7; d=mp.mpc(-1,4)/9
    B=[mp.mpc(0)]+[mp.mpc((19*j+7)%23-11,(13*j+5)%17-8)/19 for j in range(1,L)]
    w=mp.mpc(0); wprev=mp.mpc(0)
    u=[]
    for n in range(512):
        if n>=2:
            src=B[n-1] if n-1<len(B) else 0
            w,wprev=2*eta*w-eta**2*wprev+eta*src,w
        u.append(w+eta**n*(h+n*d))
    actual=norm2(u)
    pred=mp.fsum(port_energy_scan(B,eta,h,d))
    return {'b':b,'finite_interior_ports':L-1,'direct_synthesis_layers':len(u),
            'energy_scan_relative_error':scalar(rel(actual,pred))}

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--output',default='carry_molecular_tfvd_green_results.json')
    p.add_argument('--dps',type=int,default=90)
    p.add_argument('--terms',type=int,default=32)
    p.add_argument('--layers',type=int,default=160)
    args=p.parse_args()
    if args.layers<34: raise ValueError('need at least 34 layers')
    mp.mp.dps=args.dps
    rows=[]
    for b,m,k,r in [(2,1,2,1),(2,7,2,1),(3,1,1,1),(5,1,1,2),(11,1,1,5)]:
        for t,y in [(0,0),(14,0),(100,0),(14,.75)]:
            rows.append(audit(b,m,k,r,t,y,args.terms,args.layers))
    keys=[k for k in rows[0] if 'error' in k and k!='omitted_cross_relative_error']
    summary={k:scalar(max(mp.mpf(x[k]) for x in rows)) for k in keys}
    # Check numerical identities and the independently evaluated analytic sum.
    tol=mp.mpf('1e-35')
    for name,value in summary.items():
        if name.startswith('vertical_modal') or name.startswith('cutoff') or name.startswith('infinite_port'):
            # These also include analytic-series and finite vertical prefix truncation.
            assert mp.mpf(value)<tol,(name,value)
        else:
            assert mp.mpf(value)<tol,(name,value)
    generic=[generic_port_audit(b) for b in (2,3,5,11)]
    assert max(mp.mpf(r['energy_scan_relative_error']) for r in generic)<tol
    report={'status':'PASS','dps':args.dps,'cases':len(rows),'generic_port_cases':generic,'summary':summary,'rows':rows}
    with open(args.output,'w') as f:json.dump(report,f,indent=2)
    print(json.dumps({k:v for k,v in report.items() if k!='rows'},indent=2))
if __name__=='__main__':main()
