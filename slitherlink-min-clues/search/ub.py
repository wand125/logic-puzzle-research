import subprocess,sys,time
CL={(3,6):1,(4,3):1,(4,4):2,(4,5):1,(4,6):2,(5,4):1,(5,6):1,(6,4):2,(6,5):1,(6,6):2,(6,7):1,(7,4):1}
def board(n,off):
    return ''.join(str(CL[(y-off,x-off)]) if (y-off,x-off) in CL else '.' for y in range(n) for x in range(n))
for n,off in [(11,0),(5,-3),(7,-2),(15,2),(21,5),(31,10),(41,15)]:
    t=time.time()
    r=subprocess.run(['target/release/slither_minclue'],input=f"{n} {n} 3 {board(n,off)}\n",capture_output=True,text=True).stdout.split('\n')
    print(n,r[-2],round(time.time()-t,2))
    if n==11:
        for y in range(n): print(r[0][y*n:(y+1)*n])
