# Complete Gap & Parameter Traceability Audit (`Run #48` / `v1.0.0`)

**Author:** Andrew C. Beale (AKA Bealey) — Verwood, Dorset, England  
**Verified Baseline:** CI Run `#48` (`8,056 / 8,056` jobs, `0 sorryAx`, `0 native_decide`, SHA-256 `96859ea8e9e164d33e04b5ed1c187f1693c6311dc8293dc0deb40d958091b98c`)

---

## 1. Exact Status of All 10 Parameters in `global_collatz_convergence_of_fejer_weyl`

For `TrustedCore.GlobalConvergenceStatement` (`1 -> infinity`) to become **unconditional** (`0` theorem parameters), every parameter below must be replaced by a concrete Lean 4 definition and proof:

1. **`h_barina` (`BarinaBaseFloor`, $1 \le n < 2^{71}$):** External computational base floor (matches D. Barina's verified $2^{71}$ frontier directly via `mem_dyadicShell_log2_succ`, eliminating any $[2^{71}, 2^{72})$ strip gap). *Status: External computational floor (assumed).*
2. **`survives` (`Nat -> Prop`):** Survivor predicate on shell $[2^{B_s-1}, 2^{B_s})$. *Status: Ready to wire from `Step38Exit.lean`.*
3. **`h_not_survives_descends`:** Proof that $\neg\mathrm{survives}(n) \implies \exists m < n, \mathrm{collatzIter}\ j\ n = m$. *Status: Ready to wire from `Step38Exit.lean` + archived `Theorems 105a-114b`.*
4. **`F` (`FejerSpectralDecomposition B_s survives`):** Concrete Fejer kernel majorant on $[2^{B_s-1}, 2^{B_s})$. *Status: Pending concrete instantiation.*
5. **`h_mu` ($\mathrm{mainTerm} \le 286 / 10^{13}$):** Zero-frequency quota bound. *Status: Ready to wire from `SixAdicQuota.lean` / `Step38Exit.lean`.*
6. **`h_err_split` ($|\mathrm{errorTerm}| \le 240/2401 + 1/2000 + |E_{\mathrm{high}}|$):** Low-motif and margin-guard split. *Status: Ready to wire from `LowMotifTransfer.lean` and `MarginGuardTube.lean`.*
7. **`h_decomp` ($E_{\mathrm{high}} = E_{\mathrm{diag}} + E_{\mathrm{cross}}$):** High-motif diagonal/off-diagonal split. *Status: Definitional once `F` is instantiated.*
8. **`h_diag` ($|E_{\mathrm{diag}}(B_s)| \le 840 / 1000$ for all $B_s \ge 72$):** Self-echo bound. *Status: OPEN ANALYTIC FRONTIER (unsolved).*
9. **`h_weyl` & `h_trunc` ($|E_{\mathrm{cross}}| \le W_{\mathrm{env}} + |R_{\mathrm{trunc}}|$, $|R_{\mathrm{trunc}}| \le 3/1000$):** Cross-error envelope split. *Status: Pending concrete instantiation.*
10. **`h_env_decay`, `hH`, `hC_nonneg`, `hC_upper` ($W_{\mathrm{env}} \le C_{\mathrm{weyl}}/(H+1)$, $H \ge 200$, $0 \le C_{\mathrm{weyl}} \le 11$):** Weyl/van der Corput overlap decay. *Status: OPEN ANALYTIC FRONTIER (unsolved).*

---

## 2. Why `Ext31UnverifiedDraft.lean` (`theorem_141b`) Was Quarantined
* Archived draft `theorem_141b_beale_unconditional_collatz_conjecture` attempted a zero-hypothesis proof using `theorem_115c_mod57_tree_certificate` and `theorem_122b_ext31_tree_certificate`, which assumed every odd class outside `inMod57EightClasses` accumulates $\ge 31$ halvings in 19 odd steps.
* That assumption is mathematically false for trajectories that dip below their starting value early (e.g., at step 3 or 6) and rebound within 19 steps. Accordingly, `Ext31UnverifiedDraft.lean` was excluded from `Run #48`, leaving `global_collatz_convergence_of_fejer_weyl` (`0 sorry`) as the verified conditional reduction.
