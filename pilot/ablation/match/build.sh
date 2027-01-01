set -eu
for spec in 1.85.1:19 1.100.1:23; do
rustc +${spec%:*} -Ctarget-cpu=x86-64-v3 -Copt-level=3 --emit=llvm-ir,link match/kernel.rs -o r${spec#*:}
done
