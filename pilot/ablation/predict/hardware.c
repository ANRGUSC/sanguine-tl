// One hardware event per execution. Use events 0,1,3,5 (cycles, instructions, cache misses, branch misses).
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <sys/ioctl.h>
#include <time.h>
#include <sys/syscall.h>
#include <stdio.h>
#include <unistd.h>
#include <stdlib.h>
static int fd=-1,i;
int clock_gettime(clockid_t c,struct timespec *t){
 int j=i++%6;
 if(fd<0){
 struct perf_event_attr a={.size=sizeof(a),.type=PERF_TYPE_HARDWARE,.config=atoi(getenv("EV")),.disabled=1,.exclude_kernel=1,.exclude_hv=1,.pinned=1};
 fd=syscall(SYS_perf_event_open,&a,0,-1,-1,0);
 if(fd<0){perror("perf_event_open");_exit(77);}}
 if(j==0||j==2){if(ioctl(fd,PERF_EVENT_IOC_RESET,0)||ioctl(fd,PERF_EVENT_IOC_ENABLE,0))_exit(78);}
 if(j==1||j==END){unsigned long long count;
 if(ioctl(fd,PERF_EVENT_IOC_DISABLE,0)||read(fd,&count,sizeof count)!=sizeof count)_exit(79);
 dprintf(2,"%d %d %llu\n",(i-1)/6,j==1?0:1,count);}
 return syscall(SYS_clock_gettime,c,t);
}
