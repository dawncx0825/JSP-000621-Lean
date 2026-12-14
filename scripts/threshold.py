# Arithmetic implications only. These witnesses are numbers, not real sets.
for n in range(1, 101):
    old=(6*n+4+10)//11
    requested=(5*n+8)//9
    if n<47: assert old >= requested
    if n==47: assert (old, requested)==(26,27)
    if old<requested:
        t=n-old
        mmin=(11*t-3*n+1)//2
        print(n,old,requested,t,mmin,n-2)
        assert 18*mmin>17*n
