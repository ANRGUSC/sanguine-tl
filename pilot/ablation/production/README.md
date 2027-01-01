# Integrated SRTL and Sanguine-TL graph comparison

Use Python 3 to run `python3 production/report.py` from pilot/ablation to recover results from the archived logs. The workload is construction plus all-state AG labeling on a parsed table. Do not mix these times with construction plus two queries. Rust invariant checking and Blood LTL checking occur outside the reported phases. They may affect the heap entering subsequent repetitions.

## Reproduction

Use the working directory described in ../match/README.md. Prepare the three pinned inputs and updated Blood executable there, then generate the other inputs with ../predict/README.md. Confirm the hashes in predict/models.json. The comparison script verifies input bytes and full AG labels. Build ANRGUSC/stateright-tl [752f1065](https://github.com/ANRGUSC/stateright-tl/commit/752f10658f331604d74eef541cb0ccd31afc6cba) in mainrust with rustc 1.100.1. The default branch is temporal. See [PR 28](https://github.com/ANRGUSC/stateright-tl/pull/28). Use Blood 0.0.28 and ANRGUSC/sanguine-tl 27c7ba7e with verify from the pinned SDK revision. The machine was a shared Linux AMD EPYC 9V74 VM with glibc 2.41 and no CPU pinning.

From pilot/ablation with the input and source checkouts in place, run the following. Use a copy to avoid overwriting the archive.

    cp production/Cargo.lock mainrust/
    (cd mainrust && cargo build --locked --release --features temporal --example compact_bench)
    gcc -O2 -shared -fPIC -DEND=3 predict/trace.c -o trace3.so
    gcc -O2 -shared -fPIC -DEND=3 production/trace4.c -o trace4.so
    python3 production/compare.py
    python3 production/report.py

The two probes account for six clock calls per trial in Blood and four in Rust. Use only on these single-threaded benchmark binaries. The Rust probe's initial trial-number divisor was corrected and both trace sets regenerated. Timings come from separate, uninstrumented processes. Input creation, parsing, post-hoc conversion to full Rust rows, and exploration of the original protocols are outside the measured workload. Trace columns have the definitions in ../predict/README.md.

## Interpretation

Table keys 0, 1 and 2 denote Raft, clean Malachite and faulty Malachite. Standard and compact use the same table model with hash interning and BFS. Import and blood use direct BFS-numbered input. Compact and import specialize state AG, while standard and Blood evaluate the formula using their ordinary CTL interfaces. The comparison therefore changes more than forward storage.

Eight blocks rotate a shuffled sequence and reverse its rotations. Each fresh process runs four trials. Data rows [model, block, variant, samples] hold trial, build ns and AG ns, with an extra excluded G column in Blood. Drop the first trial, take the median of three within-process sums and the median over eight blocks. First and range columns in results.txt give the initial-trial median and the range of retained process medians. The final three columns, when present, are median minor faults across build and AG, net usable host allocation at end of build and peak increase in usable host bytes during build. Policy 0 uses default settings. Policy 1 sets MALLOC_TRIM_THRESHOLD_=33554432 and MALLOC_MMAP_THRESHOLD_=4194304 only for the two direct binaries and the two Malachite inputs. The backend changes no allocator settings.
