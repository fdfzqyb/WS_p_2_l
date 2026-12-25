# Exact splitting threshold for odd m: scans l downward from Theta(m) (data/odd_threshold_free_set.txt) and reports the largest l for which [1,2l+3] splits into two weakly l-sum-free sets mod m.
# Uses the class-level CP-SAT solver ws_cls.py with jmax=3 (part sizes up to l+5 are encoded; a solver timeout raises, so every "not splittable" below is a proved infeasibility of the model). usage: python3 odd_split_scan.py m
import sys, time
sys.path.insert(0,'/home/user/ws_p_2_l/scripts')
from ws_cls import feasible
THETA={5:5,7:11,9:9,11:6,13:27,15:19,17:44,19:15,21:45,23:65}
m=int(sys.argv[1]); jmax=3
t0=time.time()
for l in range(THETA[m], 1, -1):
    try:
        ok,_=feasible(m,l,2*l+3,jmax,workers=4,timelimit=600)
    except RuntimeError as e:
        print("m",m,"l",l,"UNKNOWN",e,flush=True); continue
    print("m",m,"l",l,"splittable" if ok else "not splittable",round(time.time()-t0),"s",flush=True)
    if ok:
        print("RESULT m",m,"Theta_split",l,"Theta",THETA[m],"proved m(m+3)/4",m*(m+3)/4,flush=True); break
