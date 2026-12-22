import numpy as np
def fractional(data,x,t,hi):
    rng=np.random.default_rng(10)
    out=[]
    for (r,g),(keys,m,e) in data.items():
        n=len(keys)
        M=(m@x).reshape(n,n)
        E=(e@x).reshape(n,n)
        if M.sum()<=1e-8:
            continue
        E/=M.sum()
        M/=M.sum()
        d=(E-hi*M).sum(axis=1)
        h=np.array([.01,.02,.035,.05,.065,.08,.1,.13,.16,.2,.25,.3])
        s=np.tile(h, 18)
        z=rng.choice([-1.,1.],size=(n,len(s)))
        for step in range(32):
            for i in rng.permutation(n):
                w=(hi-8*t)/s-8*t
                v=E[i]@z-E[i,i]*z[i]+d[i]+w*(M[i]@z-M[i,i]*z[i])
                z[i]=np.clip(-v/np.maximum(E[i,i]+w*M[i,i],1e-12),-1,1)
            if step>10 and step%3==0:
                s=np.sqrt(np.maximum(1e-6,((M@z)*z).sum(axis=0)))
        z = np.unique((np.rint(z.T*10)/10),axis=0).T
        dev = np.sqrt(np.maximum(0,((M@z)*z).sum(axis=0)))
        y = np.clip(np.rint(dev*1000),1,1000).astype(int)
        delta = (((E@(z+1))*(z+1)).sum(axis=0)-2*hi*(M@z).sum(axis=0))
        deficit = delta-8*t*(1+dev**2)+(hi-8*t)*(y*.001+dev**2/(y*.001))
        for j in np.argsort(deficit)[:4]:
            if deficit[j] < -1e-6:
                out.append((float(deficit[j]), (r,g,tuple(np.rint(10*z[:,j]).astype(int).tolist()),int(y[j]))))
    return sorted(out)
