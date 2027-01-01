#define _GNU_SOURCE
#include <time.h>
#include <unistd.h>
#include <sys/syscall.h>
#include <malloc.h>
#include <stdio.h>
#include <sys/resource.h>
#include <stdint.h>
extern void *__libc_malloc(size_t),*__libc_calloc(size_t,size_t),*__libc_realloc(void*,size_t),*__libc_memalign(size_t,size_t);
extern void __libc_free(void*);
typedef struct {long alloc,resize,release,req,moves,payload,live,peak;} Stats;
static Stats x;
static int active,step;
static struct rusage before;
static void add(void*p,size_t n){if(p&&active){x.req+=n;x.live+=malloc_usable_size(p);if(x.live>x.peak)x.peak=x.live;}}
void *malloc(size_t n){void*p=__libc_malloc(n);if(active)x.alloc++;add(p,n);return p;}
void *calloc(size_t a,size_t b){void*p=__libc_calloc(a,b);if(active)x.alloc++;add(p,a*b);return p;}
int posix_memalign(void**dest,size_t a,size_t n){if(a<sizeof(void*)||(a&(a-1)))return 22;void*p=__libc_memalign(a,n);if(!p)return 12;*dest=p;if(active)x.alloc++;add(p,n);return 0;}
void free(void*p){if(p&&active){x.live-=malloc_usable_size(p);x.release++;}__libc_free(p);}
void *realloc(void*p,size_t n){
 size_t old=(active&&p)?malloc_usable_size(p):0;uintptr_t addr=(uintptr_t)p;
 void*q=__libc_realloc(p,n);
 if(active){x.resize++;if(q||!n)x.live-=old;if(addr&&q&&(uintptr_t)q!=addr){x.moves++;x.payload+=old<n?old:n;}add(q,n);}return q;
}
int clock_gettime(clockid_t c,struct timespec *t){
 int i=step++%6;
 if(i==0||i==2){x=(Stats){0};getrusage(RUSAGE_SELF,&before);active=1;}
 if(i==1||i==END){active=0;struct rusage after;getrusage(RUSAGE_SELF,&after);
 char b[512];int n=snprintf(b,sizeof b,"%d %d %ld %ld %ld %ld %ld %ld %ld %ld %ld\n",(step-1)/6,i==1?0:1,x.alloc,x.resize,x.release,x.req,x.moves,x.payload,x.live,x.peak,after.ru_minflt-before.ru_minflt);write(2,b,n);}
 return syscall(SYS_clock_gettime,c,t);
}
