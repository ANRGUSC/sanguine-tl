#include <linux/perf_event.h>
#include <unistd.h>
#include <sys/syscall.h>
#include <stdio.h>
int main(){int events[]={0,1,3,5};for(int i=0;i<4;i++){
struct perf_event_attr a={.size=sizeof(a),.type=PERF_TYPE_HARDWARE,.config=events[i],.exclude_kernel=1,.exclude_hv=1};
int fd=syscall(SYS_perf_event_open,&a,0,-1,-1,0);
printf("event %d fd %d\n",events[i],fd);if(fd<0)perror("perf_event_open");else close(fd);}}
