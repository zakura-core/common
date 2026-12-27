# job list for the full-model battery: geometry, family, count
c13={0:40,1:15,2:15,3:15,4:40,5:30,6:10,7:2,8:30,9:30,10:2,11:10,12:20,13:10,14:20,15:15,16:15}
c16={0:12,1:6,2:6,3:6,4:20,5:12,6:5,7:1,8:12,9:12,10:1,11:5,12:8,13:5,14:8,15:6,16:6}
c17={0:6,1:3,2:3,3:3,4:10,5:6,6:2,7:1,8:6,9:6,10:1,11:2,12:4,13:3,14:4,15:3,16:3}
cf13={0:10,3:6,4:15,5:10,8:10,9:10,12:6,14:6}
cf16={0:5,3:3,4:8,5:5,8:5,9:5,12:3}
cf17={0:2,3:1,4:3,5:2,8:2}
jobs=[]
for g,c in [("ks13",c13),("js2",c16),("pay1",c16),("orc",c16),("sap",c16),("full13",cf13),("full16",cf16),("ksv",c17),("k69",c17),("p100",c17),("full17",cf17)]:
    for f,n in c.items():
        # split long jobs so that the four workers stay balanced
        per = 10 if g.endswith("13") else (6 if "16" in g or g in("js2","pay1","orc","sap") else 3)
        i=0
        while n>0:
            m=min(n,per); jobs.append((g,f,1000+f*10+i,m)); n-=m; i+=1
for g,f,s,m in jobs: print(g,f,s,m)
