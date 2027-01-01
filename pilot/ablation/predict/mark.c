#define _GNU_SOURCE
#include <time.h>
#include <unistd.h>
#include <sys/syscall.h>
int clock_gettime(clockid_t c,struct timespec *t){char v='0'+c;write(2,&v,1);return syscall(SYS_clock_gettime,c,t);}
