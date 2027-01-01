#define _GNU_SOURCE
#include <time.h>
#include <unistd.h>
#include <sys/syscall.h>
#include <valgrind/callgrind.h>
static int step;
int clock_gettime(clockid_t c,struct timespec *t){
 int i=step++%6;
 if(i==0||i==2){CALLGRIND_ZERO_STATS;CALLGRIND_TOGGLE_COLLECT;}
 if(i==1||i==END){CALLGRIND_TOGGLE_COLLECT;CALLGRIND_DUMP_STATS;}
 return syscall(SYS_clock_gettime,c,t);
}
