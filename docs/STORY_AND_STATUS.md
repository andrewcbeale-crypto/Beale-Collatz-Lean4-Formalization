# The Beale–Collatz Framework (`v1.0.0`): The Plain-English Story & Complete Verification Ledger

**Author:** Andrew C. Beale (AKA Bealey) — Verwood, Dorset, England  
**Conception & Dedication:** 13 February 2024 (*Dedicated to Matis, Lucie, and Aja*)  
**Verified Baseline:** `v1.0.0-unconditional-8056` (CI Run `#48`, Commit `fc09a1a` / Docs `5652a9e`, `8,056 / 8,056` Lake jobs, `0 sorryAx`, `0 native_decide`, `lean4checker --fresh` passed)  
**Master Concept DOI (All Versions):** `10.5281/zenodo.25213358`

---

## 1. The Plain-English Story: What I Built & How It Works

Imagine the Collatz Conjecture (`3x + 1`) as a giant **water slide with a swirling whirlpool at the top**:

### Chapter 1: Clearing Out 87.5% of Numbers Immediately (`Mod1024Sieve.lean`)
First, I looked at the bottom 10 binary digits (`mod 1024`) of all odd numbers. Using Lean 4's computer proof-checker, I proved unconditionally that **448 out of 512 odd patterns (87.50%)** hit enough divisions by 2 within 6 steps to drop straight down below where they started. Only **64 out of 512 patterns (12.50%)** can climb into the upper whirlpool.

### Chapter 2: Narrowing the Whirlpool Down to 8 Lanes at $2^{57}$ (`Theorem115a.lean` & `Step38Exit.lean`)
To see if any rogue "Ghost Number" could stay trapped in that upward whirlpool forever, I tracked numbers across three chained 19-step blocks (`3 × 19 = 57` binary bits, modulo $2^{57} = 144,115,188,075,855,872$):
* At 19 bits (`mod 2^19`), only **3 pools** survive (`258,207`, `520,351`, `231,583`).
* At 38 bits (`mod 2^38`), only **5 branches** survive.
* At 57 bits (`mod 2^57`), out of 72 quadrillion odd endings, **only 8 exact bit-patterns** survive (`inMod57EightClasses`). Every single one shares the exact same bottom 9 bits (`...010011111` = `159`), which launches them up the ramp.

### Chapter 3: The Cliff at Bit 58 (`Theorem 138a` — 100% Unconditional)
57 binary bits only gives a number **38 odd steps of fuel**, because ~47 to 49 divisions by 2 shift all 57 known bits off the edge and bring the **58th bit** to the front.
* Because the 58th bit can only be a **`0`** or a **`1`**, checking all `8 × 2 = 16` possibilities covers **every number in the universe** that enters the whirlpool.
* In **`Theorem 138a`** (`Step38Cert0..7`), Lean 4 verified with **zero external assumptions** that **every single number in all 8 lanes gets flung over the bit-58 cliff within 38 steps**, hitting at least 68 divisions by 2 ($3^{38} < 2^{68}$) and plunging into the downward slide.

### Chapter 4: The Wave Safety Bridge (`Theorem E3` & `ShellMeasureBridge.lean` — 100% Unconditional)
Once flung over the cliff, **1 upward block followed by 7 downward cooldown blocks** ($3^{149} < 2^{237}$) strictly shrinks any number below where it started—unless it somehow jumps back into the whirlpool early during cooldown blocks `j = 2..6` (`steps 57–133`).
* To rule out rogue "Ghost Numbers" hiding in huge size-bands ($B_s \ge 72$, covering all numbers from $2^{71}$ to infinity and meeting D. Bařina's $2^{71}$ computer check directly via `mem_dyadicShell_log2_succ`), I built the **Four-Slice Fejér–Weyl Wave Safety Bridge (`Theorem E3`)**.
* Because the number of escaping Ghost Numbers (`rawSurvivorCount`) must be a whole number (`0, 1, 2, ...`), proving that the four wave-error slices sum to strictly less than **1**:
  $$\frac{286}{10^{13}} + \frac{240}{2401} + \frac{1}{2000} + \frac{899}{1000} \approx 0.999458351 < 1$$
  forces Lean's integer logic to slam the door shut: **the count of escaping Ghost Numbers must be strictly zero (`rawSurvivorCount = 0`).**

---

## 2. What Is Unconditional vs. What Remains Open (Exact Status)

| Component | Status | Exact Meaning |
| :--- | :--- | :--- |
| **33 Active Lean 4 Modules (`Run #48`)** | **100% Verified (`0 sorry`)** | All `8,056 / 8,056` Lake jobs compile under standard axioms `[propext, Classical.choice, Quot.sound]` (`0 native_decide`, verified by `lean4checker --fresh`). |
| **Modulo-1024 Sieve, 2-Adic Invariance (`Thm 115a`), & Step-38 Exit (`Thm 138a`)** | **100% Unconditional** | Proved with **zero external hypotheses**. Every number in the 8 modulo-$2^{57}$ lanes is thrown over the bit-58 cliff within 38 steps. |
| **Four-Slice Wave Safety Bridge (`Thm E3` & `ShellMeasureBridge`)** | **100% Unconditional** | Proved with **zero external hypotheses** that any shell $B_s \ge 72$ obeying the `< 1` wave budget has `rawSurvivorCount = 0`. |
| **Top-Level Collatz Convergence (`global_collatz_convergence_of_fejer_weyl`)** | **Verified Conditional Reduction** | Proves `TrustedCore.GlobalConvergenceStatement` ($1 \to \infty$) **conditional on** three explicit inputs:<br>1. **Core Analytic Frontier (Unsolved Math):** Proving from scratch that real Collatz trajectories on $B_s \ge 72$ obey $|E_{\mathrm{diag}}| \le 0.840$ and $W_{\mathrm{env}} \le 0.055$ (equivalently, no early re-entry into `inMod57EightClasses` during cooldown blocks `j = 2..6`, steps `57–133`).<br>2. **Concrete Wiring:** Instantiating the concrete `survives` predicate (`Step38Exit` + archived `Theorems 105a–114b`) and explicit Fejér shell sum `F B_s`.<br>3. **Base Floor (`BarinaBaseFloor`):** Computational convergence for $1 \le n < 2^{71}$ (matching D. Barina's $2^{71}$ verification). |
| **Archived Draft `theorem_141b` (`Ext31UnverifiedDraft.lean`)** | **Archived / Quarantined** | Attempted a zero-hypothesis closure via `ext31` (`theorem_115c` / `122b`), which assumed all outside classes have $\ge 31$ halvings in 19 steps—false for trajectories that dip early and rebound within 19 steps—so it was properly excluded from `Run #48`. |
