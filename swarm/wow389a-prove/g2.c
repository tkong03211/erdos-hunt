// read graph6 from stdin; for each graph compute gamma2, m, q (index k given by mode), a
// mode: argv[1] = "ceil" | "main" | "floor"; prints graphs with gamma2 - RHS >= thr (argv[2])
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n; static unsigned adj[64];
static int popc(unsigned x){return __builtin_popcount(x);}
int gamma2(void){
  // exact: iterate sizes
  unsigned full=(1u<<n)-1;
  int best=n;
  for(unsigned D=0; D<=full; D++){
    int s=popc(D); if(s>=best) continue;
    int ok=1;
    for(int v=0;v<n&&ok;v++) if(!(D>>v&1)) if(popc(adj[v]&D)<2) ok=0;
    if(ok) best=s;
  }
  return best;
}
int main(int argc,char**argv){
  const char*mode=argc>1?argv[1]:"ceil"; int thr=argc>2?atoi(argv[2]):0;
  char line[256]; long cnt=0; int maxgap=-1000; char maxg[256]="";
  while(fgets(line,sizeof line,stdin)){
    line[strcspn(line,"\n")]=0;
    n=line[0]-63; memset(adj,0,sizeof adj);
    int bit=0; const char*p=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){
      int byte=bit/6, off=5-bit%6; if((p[byte]-63)>>off&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} bit++; }
    int deg[64],cntd[64]={0},a=0; for(int v=0;v<n;v++){deg[v]=popc(adj[v]);cntd[deg[v]]++; if(deg[v]<=2)a++;}
    int m=0; for(int d=0;d<n;d++) if(cntd[d]>m)m=cntd[d];
    int k; if(!strcmp(mode,"ceil")) k=(n+3)/4; else if(!strcmp(mode,"main")) {if(n%4) continue; k=n/4;} else {k=n/4; if(k<1)k=1;}
    // sorted degree index k (1-based)
    int s[64]; for(int v=0;v<n;v++)s[v]=deg[v];
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if(s[j]<s[i]){int t=s[i];s[i]=s[j];s[j]=t;}
    int q=s[k-1]; int rhs=m*(q+a)-1; cnt++;
    if(rhs>=n) { if(rhs - n > -1000 && n-rhs>maxgap && 0){} continue; }
    int g=gamma2(); int gap=g-rhs;
    if(gap>maxgap){maxgap=gap; strcpy(maxg,line);}
    if(gap>=thr) printf("%s n=%d g2=%d m=%d q=%d a=%d rhs=%d gap=%d\n",line,n,g,m,q,a,rhs,gap);
  }
  fprintf(stderr,"count=%ld maxgap=%d at %s\n",cnt,maxgap,maxg);
}
