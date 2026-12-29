/* Standalone finite calculation for the six early pairs for the early state bound.
   Q-rank >= rank modulo p. For the other direction reconstruct independent
   rational kernel vectors in free-coordinate form and verify over Z. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
#include <string.h>
typedef int64_t i64;
static i64 P;
enum { ROWS=1246, COLS=792 };
typedef struct { int v[5], d; } Vec;
static Vec U[COLS], V[COLS];
static int next[COLS][4];
static int cnt[10], cnt5[8], row_count[10];
static int M[ROWS][COLS],D[COLS][COLS];
static i64 A[ROWS][COLS];
static void comps(Vec *t,int *n,Vec v,int i,int d,int left){
    if(i==d-1){v.v[i]=left;t[(*n)++]=v;return;}
    for(int k=0;k<=left;k++){v.v[i]=k;comps(t,n,v,i+1,d,left-k);}
}
static int choose5(int s){return s*(s-1)*(s-2)*(s-3)*(s-4)/120;}
static void generate(void){
    int n=0,m=0;
    for(int i=0;i<=9;i++) {
        comps(U,&n,(Vec){.d=i},0,4,i); cnt[i]=n;
        if(i<=7){comps(V,&m,(Vec){.d=i},0,5,i);cnt5[i]=m;}
    }
    for(int i=0;i<n;i++) for(int a=0;a<4;a++) if(U[i].v[a]){
        Vec x=U[i];x.v[a]--;
        int k=0;while(k<i && memcmp(x.v,U[k].v,sizeof(x.v))) k++;
        assert(k<i);next[i][a]=k;
    }
    int used=0;
    for(int t=6;t<=9;t++){
        int r=cnt[t], c=cnt5[t==6?7:14-t];
        for(int i=0;i<r;i++) for(int j=0;j<c;j++){
            int z0=t-U[i].d+V[j].v[4],max=z0,prod=z0;
            for(int a=0;a<4;a++){
                int z=U[i].v[a]+V[j].v[a]; prod*=z;
                if(z>max)max=z;
            }
            int b=choose5(t+V[j].d+1);
            assert(72072%b==0);
            D[i][j]=(prod+prod/max)*(72072/b);
        }
        /* Successive differences use a preceding row of one lower degree. */
        for(int a=0;a<4;a++)for(int k=1;k<=t;k++)for(int i=r-1;i>=0;i--)
            if(U[i].v[a]>=k) for(int j=0;j<c;j++) D[i][j]-=D[next[i][a]][j];
        for(int i=cnt[5];i<r;i++)memcpy(M[used++],D[i],c*sizeof(int));
        row_count[t]=used;
    }
    assert(used==ROWS);
}
static i64 inv(i64 u){
    i64 r=1;for(i64 e=P-2;e;e/=2,u=u*u%P)if(e%2)r=r*u%P;return r;
}
static void rank_mod(int T,int L){
    int r=row_count[T], c=cnt5[L-1],tr=(r<c), m=tr?c:r,n=tr?r:c;
    for(int i=0;i<m;i++) for(int j=0;j<n;j++){
        int a=tr?M[j][i]:M[i][j];
        A[i][j]=(P+a%P)%P;
    }
    int k=0,piv[COLS]={0},freevar[COLS]={0};
    for(int j=0;j<n;j++){
        int p=k;while(p<m&&!A[p][j])p++;
        if(p==m){freevar[j]=1;continue;}
        i64 u=inv(A[p][j]);
        for(int a=j;a<n;a++){
            i64 h=A[k][a];A[k][a]=A[p][a]*u%P;if(p!=k) A[p][a]=h;
        }
        for(int i=k+1;i<m;i++) if(A[i][j]){
            i64 v=P-A[i][j];
            for(int a=j;a<n;a++) A[i][a]=(A[i][a]+v*A[k][a])%P;
        }
        piv[k++]=j;
    }
    printf("%d %d %d\n",m,n,k);
    for(int j=0;j<n;j++)if(freevar[j]){
        i64 x[COLS]={0}; x[j]=1;
        for(int a=k-1;a>=0;a--){
            i64 h=0;
            for(int b=piv[a]+1;b<n;b++)h=(h+A[a][b]*x[b])%P;
            x[piv[a]]=(P-h)%P;
        }
        printf("%d",j);
        for(int a=0;a<n;a++) printf(" %lld",(long long)x[a]);
        putchar('\n');
    }
}
int main(int argc,char **argv){
    assert(argc==4);
    int T=atoi(argv[1]),L=atoi(argv[2]);
    P=atoll(argv[3]);
    assert(T>=6&&T<=9&&L>=6&&L<=8&&T+L<=15);
    assert(P>=0&&P<=2147483647);
    generate();
    if(P)rank_mod(T,L);
    else {
        /* Binary integer matrix before elimination, native byte order. */
        for(int i=0;i<row_count[T];i++)fwrite(M[i],sizeof(int),cnt5[L-1],stdout);
    }
    return 0;
}
