# Reproducing the proof checks

These instructions require the original archive Kanaan-Winter-Lean-v1.zip. Compare its SHA-256 digest with the two lines on page 9 of the manuscript and with SHA256SUMS.txt. Use Python 3.10 or later. A complete run also requires Lean 4.36.0, leanchecker and a built Mathlib v4.36.0 environment. Consult the supplement README for PATH and LEAN_PATH.

From a directory containing the original ZIP and the checksum file, run the following commands on Linux.

```bash
sha256sum -c SHA256SUMS.txt
unzip Kanaan-Winter-Lean-v1.zip
cd Kanaan-Winter-Lean-v1
sha256sum -c SHA256SUMS
python3 -IB Formal/verify.py audit
WINTER_JOBS=4 python3 -IB Formal/verify.py
```

The audit checks recorded data. The last command builds and replays the mathematical modules. The recorded run covers 257 modules, 3,694 declarations and 66 named targets. For the main diagonal result, locate WinterTwin.corollary6 in Formal/Extension/WinterCorollary.lean. The earlier conditional route is separate.
