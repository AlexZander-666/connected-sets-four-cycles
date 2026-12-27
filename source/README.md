# Maximum number of connected sets in graphs with exactly four cycles

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology.
Bowen Zuo provided the ideas, decisions and methods. AI assisted with work including writing code.

This archive S contains the Lean 4 proof and reproducibility checks. Use a fresh extraction. Run from its root with Bash, Python 3.11+, GNU time, coreutils, diffutils and Git. Use Lean 4.33.1 and the exact Git checkouts in formal/lake-manifest.json, including their compiled dependencies. For example, use the package directory of a matching Mathlib checkout with mathlib itself placed alongside its dependencies. All Git trees must match the pinned commits. Cli need not be built. No external code or cached object files are supplied.

Set SPARK_LEAN_BIN to the absolute directory containing lean, lake and leanchecker, and SPARK_LEAN_PACKAGES to the absolute directory containing mathlib and the other packages. Run

    bash reproduce.sh
    bash check-article.sh

The first script verifies SOURCE.sha256, compares two finite checks with their logs, builds the project from source, checks theorem types and axioms, replays each module and tests the statement. It does not download dependencies. Logs are in formal/logs/Fresh and checks/Readback. The second script replays the audit module and Release.lean, which checks Four.solution against the expanded Article.Claim. Use another fresh extraction to repeat. The finite tests do not prove the theorem.

Read Four.solution in formal/FourCycles42.lean. Four.tours identifies actual cycles by their unoriented edge sets, with Four.same_trace_iff justifying this convention. Four.connectedSets tests induced connectivity. Four.full_decomposition takes arbitrary input graphs. Four.Realizes uses disjoint non-root vertices and the edge patterns in Four.Atom, Four.Pack and Four.Model.parts. It imposes no optimality test. Four.winner_iso compares graph isomorphism classes. The ambient order can be zero. The characterization of existence excludes all orders below six.

The mathematical question comes from Dossou-Olory, Alghafri and Gnonlonfoun, arXiv:2612.02504v1, Section 5.3(1). This proof concerns the maximum at four cycles. Source code is licensed under Apache-2.0. External libraries retain their own licenses.
