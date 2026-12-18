# Exact Straight-Line Circuit Complexity of Guards on Odd Flat Carriers

**Companion Release 29 (`v1.0.0`) of the Dual-Rail Carrier Program**

**Author:** Won Chul Yang — Independent Researcher — [ORCID 0009-0004-6447-2688](https://orcid.org/0009-0004-6447-2688) — `wcy0969@gmail.com`  
**Repository:** [`https://github.com/ycmath/odd-flat-circuit-complexity`](https://github.com/ycmath/odd-flat-circuit-complexity)  
**Continues:** Companion Release 28 ([`ycmath/odd-flat-guard-complexity`](https://github.com/ycmath/odd-flat-guard-complexity) `v1.0.0`, Version DOI [`10.5281/zenodo.25371940`](https://doi.org/10.5281/zenodo.25371940), Concept DOI [`10.5281/zenodo.25371939`](https://doi.org/10.5281/zenodo.25371939))  
**Licenses:** `Apache-2.0` (`LICENSE`, for Python verification scripts, Lean 4 formalization, tests, and JSON data) and `CC BY 4.0` (`LICENSE-text`, for the companion manuscript and documentation)

---

## Overview

Over the odd flat carrier algebra $(M_k, \wedge, \vee, P)$ ($k \ge 1$) of cardinality $2k + 3$ with carrier atoms $R_k = \{e, a_{0,\mathrm{false}}, a_{0,\mathrm{true}}, \dots, a_{k-1,\mathrm{false}}, a_{k-1,\mathrm{true}}\}$ ($|R_k| = 2k + 1$), every non-neutral orbit of the hyperoctahedral automorphism group $W_k = \mathbb{Z}_2^k \rtimes S_k$ on $R_k^n$ forms a cell $g \in \mathrm{Cell}(k, n)$ parameterized by:

- $b \in \{1, \dots, \min(m, k)\}$ occupied orbit blocks $C_0, \dots, C_{b-1}$ of sizes $c_i = |C_i| \ge 1$ with support size $m = \sum_{i=0}^{b-1} c_i \ge 1$, and
- a neutral block $B$ of size $h = |B| \ge 0$, with total arity $n = m + h \ge 1$.

A **straight-line binary-gate DAG** (`Dag n`, Def. 2.3) computes a constant-free circuit over $\{\wedge, \vee, P\}$ where binary $\wedge$ and $\vee$ gates count $1$ toward circuit size `d.size` and unary $P$ on wires costs $0$. A DAG is **leaf-only-$P$** (`Dag.IsLeafP`) if $P$ appears only on input wires (including a signed input wire serving directly as output) and never on internal gate wires or an internal-gate output wire. A circuit $G$ is an **exact guard** for cell $g$ (Def. 2.4) if on carrier-atom words $x \in R_k^n$ it satisfies the three-case specification: $G(x) = \top$ for $x \in g$, $G(x) = e$ whenever $x$ has **disjoint support** from $g$ (i.e., $x_j = e$ for every non-neutral coordinate $j \notin B(g)$, including $e^n$ and e.g. $(e, a_0)$ at $b = c_0 = h = 1$), and $G(x) = \bot$ on all remaining carrier-atom words $x \in R_k^n$. Every constant-free DAG automatically satisfies standing boundary safety $G(\bot^n) = \bot$ and $G(e^n) = e$ (Lem. 2.6), and the all-neutral cell $b = 0$ admits no exact guard. Under constant augmentation (`DagExt n` over $\{\bot, \top, e\}$), exactness is likewise defined on carrier-atom words $R_k^n$ (so e.g. $x \vee e$ is exact for $b = m = n = 1$ yet maps $\bot \mapsto e$), while our constant-$e$ upper-bound witness (Cons. 5.2 / C3) additionally satisfies strict boundary safety $G(\bot^n) = \bot$.

Companion Release 28 (`10.5281/zenodo.25371940`, Theorem 6.2(ii) and Open Problem 7.1; Prop. 2.7) closed raw-leaf formula complexity while leaving two-sided straight-line DAG bounds $\max(n - 1, b^2) \le S_{\mathrm{DAG}}(k, g) \le 3b^2 + n - 1$ (internal $P$) and $S_{\mathrm{DAG}}^{\mathrm{leaf}\text{-}P}(k, g) \le 4b^2 + 2m + h - 2b - 1$ (leaf-only $P$) for $b \ge 2$ (and $S_{\mathrm{DAG}} \le n, n+1, n+3$ for $b = 1$, with $\max(n - 1, b^2) = 1$ at $b = m = n = 1$). This release closes **all four straight-line circuit complexity models with zero open size windows** across every ambient rank $k \ge b \ge 1$ and every cell signature $(b, (c_i), h)$, and proves simultaneous optimal size with logarithmic depth in both unrestricted and leaf-only-$P$ models:

1. Exact unrestricted DAG size $S_{\mathrm{DAG}}(k, g)$ (**Thm. 3.1** / Theorem I) and exact $\{\bot, \top, e\}$-augmented unrestricted size $S_{\mathrm{DAG}}^{\bot,\top,e}(k, g) = S_{\mathrm{DAG}}(k, g)$ (**Thm. 5.1** / Theorem K).
2. Complete exact constant-free leaf-only-$P$ DAG size $S_{\mathrm{DAG}}^{\mathrm{leaf}\text{-}P}(k, g)$ across all seven regimes (**Thm. 4.1** / Theorem J, **Thms. 4.7–4.9** / Theorems C–E, **Cons. 4.10–4.14** incl. C1 & C2), together with the maximal single-join cross-bucket witness (**Prop. 4.15** / Maximal N1: all $b(b - 1)$ signed cross buckets have size $1$).
3. Complete exact constant-$e$ leaf-only-$P$ DAG size $S_{\mathrm{DAG}}^{\mathrm{leaf}\text{-}P,e}(k, g)$ (**Thm. 5.3** / Theorem F, **Cons. 5.2** / C3), showing exact invariance in every regime except $b = 2, h = 0$, where constant $e$ saves **exactly $2$ gates** ($2m + 6 + \mathbf{1}_{m = 2}$ vs. $2m + 8 + \mathbf{1}_{m = 2}$, i.e., `11` vs. `13` at $m = 2$, via a boundary-safe witness).
4. Automatic ambient-rank lifting for $b \ge 2$ target-pruned guards (**Thm. 5.4** / Theorem G, **Cor. 5.5**: target-pruning is automatic for every size-optimal exact guard, directly lifting every size-optimal constant-free `leaf-P` guard in the formalized C1/C2 regimes $b \ge 3$ or $b = 2, h \ge 1$ via $J \le (b + 1)^2 - 2$, with $b = 2, h = 0$ likewise satisfying $J = 7 \le 7$ from Lemmas 4.3 & 4.6 and full rank independence $S(k, g) = S(b, g)$ across all $k \ge b \ge 1$ following from the exact formulas).
5. Simultaneous optimal size and logarithmic depth in **both** models: $\lceil \log_2(S + 1) \rceil \le D_{\mathrm{opt}}(k, g) \le \lceil \log_2(S + 1) \rceil + 8$ (`+3` at $b = 1$, `+5` at $b = 2$ or $h \ge 1$) with sharp lower bound $C_{\mathrm{opt}} \ge 1$ at $b = c_0 = h = 1$ (**Thm. 6.3** / Theorem H, **Lem. 6.1**, **Cons. 6.2**), and $\lceil \log_2(S^{\mathrm{leaf}\text{-}P} + 1) \rceil \le D_{\mathrm{opt}}^{\mathrm{leaf}\text{-}P}(k, g) \le \lceil \log_2(S^{\mathrm{leaf}\text{-}P} + 1) \rceil + 14$ retaining all $b(b - 1)$ signed cross buckets of size $1$ in C1/C2 regimes ($b \ge 3$ or $b = 2, h \ge 1$, while $b = 2, h = 0$ has $(2, 2)$ per Lem. 4.6; **Cons. 6.4**, **Thm. 6.5**).

---

## Complete Exact Classification Across All Four Circuit Models (Table 1)

Every formula below holds identically for all ambient ranks $k \ge b \ge 1$ and all block multiplicities $c_0, \dots, c_{b-1} \ge 1$ ($m = \sum_{i=0}^{b-1} c_i$, $h \ge 0$, $n = m + h$; exactness on carrier-atom words $R_k^n$, with automatic boundary safety $G(\bot^n) = \bot$ in constant-free models and boundary-safe witnesses in constant-$e$ models). Zero open size windows remain.

| Regime | R-#28 Thm. 6.2(ii) General $P$ | **Exact $S_{\mathrm{DAG}}$ & $S_{\mathrm{DAG}}^{\bot,\top,e}$** (`Thm. 3.1`, `Thm. 5.1`) | R-#28 Thm. 6.2(ii) `leaf-P` | **Exact $S_{\mathrm{DAG}}^{\mathrm{leaf}\text{-}P}$** (`Thm. 4.1`, `Thms. 4.7–4.9`) | **Exact $S_{\mathrm{DAG}}^{\mathrm{leaf}\text{-}P,e}$** (`Thm. 5.3`) |
| --- | --- | --- | --- | --- | --- |
| $b = 1,\; h = 0$ | $\max(n - 1, 1) \le S \le n$ | **$n$** | $\max(n - 1, 1) \le S \le 2n - 1$ | **$2n - 1$** | **$2n - 1$** |
| $b = 1,\; h \ge 1,\; c_0 = 1$ | $n - 1 \le S \le n + 1$ | **$n + 1$** | $n - 1 \le S \le n + 2$ | **$n + 2$** | **$n + 2$** |
| $b = 1,\; h \ge 1,\; c_0 \ge 2$ | $n - 1 \le S \le n + 3$ | **$n + 2$** | $n - 1 \le S \le n + c_0 + 3$ | **$n + c_0 + 3$** | **$n + c_0 + 3$** |
| $b = 2,\; h = 0,\; m = 2$ | $4 \le S \le 13$ | **$9$** ($n + 7$) | $4 \le S \le 15$ | **$13$** | **$11$** (`-2` gates) |
| $b = 2,\; h = 0,\; m \ge 3$ | $\max(n - 1, 4) \le S \le n + 11$ | **$n + 7$** | $\max(n - 1, 4) \le S \le 2m + 11$ | **$2m + 8$** | **$2m + 6$** (`-2` gates) |
| $b = 2,\; h \ge 1$ | $\max(n - 1, 4) \le S \le n + 11$ | **$n + 7$** | $\max(n - 1, 4) \le S \le 2m + h + 11$ | **$2m + h + 7$** | **$2m + h + 7$** |
| $b \ge 3,\; h = 0,\; m = b$ | $\max(n - 1, b^2) \le S \le 3b^2 + n - 1$ | **$2b^2 + n - b$** | $\max(n - 1, b^2) \le S \le 4b^2 - 1$ | **$2b^2 + 2$** | **$2b^2 + 2$** |
| $b \ge 3,\; h = 0,\; m > b$ | $\max(n - 1, b^2) \le S \le 3b^2 + n - 1$ | **$2b^2 + n - b$** | $\max(n - 1, b^2) \le S \le 4b^2 + 2m - 2b - 1$ | **$2b^2 + 2(m - b) + 1$** | **$2b^2 + 2(m - b) + 1$** |
| $b \ge 3,\; h \ge 1$ | $\max(n - 1, b^2) \le S \le 3b^2 + n - 1$ | **$2b^2 + n - b + 1$** | $\max(n - 1, b^2) \le S \le 4b^2 + 2m + h - 2b - 1$ | **$2b^2 + 2(m - b) + h + 2$** | **$2b^2 + 2(m - b) + h + 2$** |

### Principal Theorems & Structural Results (`paper/odd_flat_circuit_complexity_v1_0.pdf`, 44 pp.)

1. **Section 3 — Exact Unrestricted DAG Complexity (`Thm. 3.1` / Theorem I)**: Proved via constructive target-pruning (`Lem. 3.2` / I1, with strict size drop when unpruned), the exact top-gate accounting identity $S(D') = 2J - 1 + A + F_{\mathrm{top}}$ (`Lem. 3.3` / I2), occupied-block bounds $d_i \ge 2t_i - 1$ and $\mu_i + 2d_i \ge c_i + 1$ under the nondegeneracy hypothesis $b \ge 2$ or $c_0 \ge 2$ (`Lem. 3.4` / I3), the signed neutral-graph bound $\mu_B + 2E \ge h + 2$ for $h \ge 1$ (`Lem. 3.5` / I4), $b(b - 1)$ signed cross buckets for $b \ge 2$ (`Lem. 3.6` / I5), and the $h = 0$ / $b = 1$ sharpenings (`Lem. 3.7` / I6), matched by explicit constructions (`Cons. 3.8–3.10`).
2. **Section 4 — Complete Exact Leaf-Only-$P$ Complexity (`Thm. 4.1` / Theorem J, `Thms. 4.7–4.9` / Theorems C–E, `Prop. 4.15` / Maximal N1)**: Built on separate-sign block bounds (`Lem. 4.2` / J1), joint signed block connectivity (`Lem. 4.3` / Lemma A), the final-two-joins isolation obstruction (`Lem. 4.4` / Lemma B), the $b = 1, h \ge 1$ neutral-filter invariant (`Lem. 4.5` / J2), and four oriented cross joins for $b = 2, h = 0$ (`Lem. 4.6` / J3). Exact matching bounds are achieved by `Cons. 4.10` ($b = 1$), `Cons. 4.11` (split J1 for $b = 2, h = 0$), `Cons. 4.12` (C2, 11-gate core achieving $2m + h + 7$ for $b = 2, h \ge 1$, e.g., `12` at $m = 2, h = 1$; see `Rem. 4.13` for the naive-split counterexample), and `Cons. 4.14` (C1, unified circuit achieving $2b^2 + 2(m - b) + h + 2 - \mathbf{1}_{h = 0 \land m > b}$ for all $b \ge 3, h \ge 0$). **Proposition 4.15 (Maximal N1)** shows that C1 and C2 place **exactly $1$ surviving join in every one of the $b(b - 1)$ signed cross buckets** ($b(b - 1)/b(b - 1)$ for $b \ge 3, h \ge 0$ and $2/2$ for $b = 2, h \ge 1$), maximally refuting the two-gates-per-cross-bucket heuristic.
3. **Section 5 — Constant Augmentation & Automatic Rank Lifting (`Thm. 5.1`, `Cons. 5.2`, `Thm. 5.3`, `Thm. 5.4`, `Cor. 5.5`)**:
   - **Theorem 5.1 (Theorem K)**: Exact $\{\bot, \top\}$ elimination gives zero binary-gate reduction in both models, and adjoining $\{\bot, \top, e\}$ gives zero reduction in unrestricted DAGs across every signature ($S_{\mathrm{DAG}}^{\bot,\top,e} = S_{\mathrm{DAG}}$).
   - **Theorem 5.3 (Theorem F) & Construction 5.2 (C3)**: Complete exact classification of $S_{\mathrm{DAG}}^{\mathrm{leaf}\text{-}P,e}(k, g)$ — identical to constant-free $S_{\mathrm{DAG}}^{\mathrm{leaf}\text{-}P}$ in every regime except $b = 2, h = 0$, where boundary-safe C3 attains the exact minimum $2m + 6 + \mathbf{1}_{m = 2}$ (`11` at $m = 2$, `12` at $m = 3$, `14` at $m = 4$).
   - **Theorem 5.4 (Theorem G) & Corollary 5.5**: Any target-pruned exact guard DAG over $M_b$ ($b \ge 2$) with join count $J \le (b + 1)^2 - 2$ lifts automatically to an exact guard over $M_k$ for every $k \ge b$. By strict size-drop target pruning (`Lem. 3.2`), every size-optimal exact guard is automatically target-pruned; Corollary 5.5 formalizes universal lifting for every size-optimal constant-free `leaf-P` circuit in the C1/C2 regimes ($b \ge 3$ or $b = 2, h \ge 1$), the $b = 2, h = 0$ regime also satisfies $J = 7 \le 7$ via Lemmas 4.3 & 4.6, and full ambient-rank independence $S(k, g) = S(b, g)$ across all $k \ge b \ge 1$ in all four models follows from the exact formulas (note $b = 1, c_0 = 2, h = 1$ has $3 > (1+1)^2 - 2 = 2$ joins).
4. **Section 6 — Simultaneous Optimal Size and Logarithmic Depth (`Lem. 6.1`, `Cons. 6.2`, `Thm. 6.3`, `Cons. 6.4`, `Thm. 6.5`)**:
   - **Theorem 6.3 (Theorem H — Unrestricted)**: Every size-optimal exact guard satisfies the unconditional lower bound $\lceil \log_2(S + 1) \rceil \le \operatorname{depth}(D)$ (`Lem. 6.1` + automatic pruning), Kraft-weighted balanced meet trees (`Cons. 6.2` / H-par) achieve $D_{\mathrm{opt}}(k, g) \le \lceil \log_2(S + 1) \rceil + 8$ (`+3` for $b = 1$, `+5` for $b = 2$ or $h \ge 1$), and $b = c_0 = h = 1$ ($S = 3$, depth $\ge 3$) proves $C_{\mathrm{opt}} \ge 1$.
   - **Construction 6.4 & Theorem 6.5 (`leaf-P`)**: Parallelizing C1 with balanced block/neutral trees and Kraft-balanced $M$ achieves simultaneous exact optimal size $S_{\mathrm{DAG}}^{\mathrm{leaf}\text{-}P}$, target-pruning, all $b(b - 1)$ signed cross buckets of size $1$ in C1/C2 regimes ($b \ge 3$ or $b = 2, h \ge 1$, while $b = 2, h = 0$ retains $(2, 2)$ per Lem. 4.6), and depth $\lceil \log_2(S^{\mathrm{leaf}\text{-}P} + 1) \rceil \le D_{\mathrm{opt}}^{\mathrm{leaf}\text{-}P}(k, g) \le \lceil \log_2(S^{\mathrm{leaf}\text{-}P} + 1) \rceil + 14$ across every signature.
5. **Section 7 — Open Problems (`Open Problems 7.1–7.3`)**:
   - **Open Problem 7.1**: Determine the exact sharp additive depth constants $C_{\mathrm{opt}} \in \{1, \dots, 8\}$ (unrestricted) and $C_{\mathrm{opt}}^{\mathrm{leaf}\text{-}P} \in \{0, \dots, 14\}$ (`leaf-P`).
   - **Open Problem 7.2**: Determine exact straight-line DAG complexity for general constant-free clone functions on $M_k$ beyond single-cell guards.
   - **Open Problem 7.3**: Determine exact circuit complexity when unary $P$ gates carry positive unit cost.

---

## Executed Paired DAG Benchmarks (Table 2 — 20 Representative Signatures)

Every row below matches `executed_dag_benchmarks` in `data/circuit_complexity_verification.json` (schema `2.0`), where **all five circuit variants** — unrestricted (`Thm. 3.1`), constant-free `leaf-P` (`Thm. 4.1`), constant-$e$ `leaf-P` (`Thm. 5.3`), parallel-depth unrestricted (`Thm. 6.3`), and parallel-depth `leaf-P` (`Thm. 6.5`) — are constructed, size-checked, `IsLeafP`-audited, `IsTargetPruned`-audited (`100/100` benchmark DAGs), and evaluated (`228,166` evaluations per variant; `1,140,830` total benchmark evaluations; `0` gaps and `0` failures).

| Label | $(b, h, m, n, k)$ | Blocks | R-#28 Thm. 6.2(ii) LB / Gen UB / `leaf-P` UB | **Exact $S_{\mathrm{DAG}}$** | **Exact `leaf-P`** | **Exact `leaf-P`+$e$** | **$D_{\mathrm{par}}$** | **$D_{\mathrm{par}}^{\mathrm{leaf}\text{-}P}$** | Mode & Evals / Variant |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `b1_h0_c1` | $(1, 0, 1, 1, 1)$ | `[1]` | `1` / `1` / `1` | **`1`** | **`1`** | **`1`** | `1` | `1` | exhaustive (`3`) |
| `b1_h0_c3` | $(1, 0, 3, 3, 2)$ | `[3]` | `2` / `3` / `5` | **`3`** | **`5`** | **`5`** | `3` | `3` | exhaustive (`125`) |
| `b1_h1_c1` | $(1, 1, 1, 2, 2)$ | `[1]` | `1` / `3` / `4` | **`3`** | **`4`** | **`4`** | `3` | `3` | exhaustive (`25`) |
| `b1_h2_c1` | $(1, 2, 1, 3, 2)$ | `[1]` | `2` / `4` / `5` | **`4`** | **`5`** | **`5`** | `4` | `4` | exhaustive (`125`) |
| `b1_h1_c2` | $(1, 1, 2, 3, 2)$ | `[2]` | `2` / `6` / `8` | **`5`** | **`8`** | **`8`** | `4` | `4` | exhaustive (`125`) |
| `b1_h2_c3` | $(1, 2, 3, 5, 2)$ | `[3]` | `4` / `8` / `11` | **`7`** | **`11`** | **`11`** | `5` | `5` | exhaustive (`3,125`) |
| `b2_h0_1_1` | $(2, 0, 2, 2, 2)$ | `[1, 1]` | `4` / `13` / `15` | **`9`** | **`13`** | **`11`** | `5` | `7` | exhaustive (`25`) |
| `b2_h0_2_1` | $(2, 0, 3, 3, 2)$ | `[2, 1]` | `4` / `14` / `17` | **`10`** | **`14`** | **`12`** | `5` | `8` | exhaustive (`125`) |
| `b2_h0_2_2` | $(2, 0, 4, 4, 2)$ | `[2, 2]` | `4` / `15` / `19` | **`11`** | **`16`** | **`14`** | `5` | `8` | exhaustive (`625`) |
| `b2_h1_1_1` | $(2, 1, 2, 3, 2)$ | `[1, 1]` | `4` / `14` / `16` | **`10`** | **`12`** | **`12`** | `6` | `9` | exhaustive (`125`) |
| `b2_h2_1_1` | $(2, 2, 2, 4, 2)$ | `[1, 1]` | `4` / `15` / `17` | **`11`** | **`13`** | **`13`** | `7` | `9` | exhaustive (`625`) |
| `b2_h1_2_1` | $(2, 1, 3, 4, 2)$ | `[2, 1]` | `4` / `15` / `18` | **`11`** | **`14`** | **`14`** | `6` | `9` | exhaustive (`625`) |
| `b3_h0_1_1_1` | $(3, 0, 3, 3, 3)$ | `[1, 1, 1]` | `9` / `29` / `35` | **`18`** | **`20`** | **`20`** | `8` | `12` | exhaustive (`343`) |
| `b3_h0_2_1_1` | $(3, 0, 4, 4, 3)$ | `[2, 1, 1]` | `9` / `30` / `37` | **`19`** | **`21`** | **`21`** | `8` | `12` | exhaustive (`2,401`) |
| `b3_h1_1_1_1` | $(3, 1, 3, 4, 3)$ | `[1, 1, 1]` | `9` / `30` / `36` | **`20`** | **`21`** | **`21`** | `7` | `12` | exhaustive (`2,401`) |
| `b3_h1_2_1_1` | $(3, 1, 4, 5, 3)$ | `[2, 1, 1]` | `9` / `31` / `38` | **`21`** | **`23`** | **`23`** | `7` | `12` | structured (`1,617`) |
| `b4_h0_1_1_1_1` | $(4, 0, 4, 4, 4)$ | `[1, 1, 1, 1]` | `16` / `51` / `63` | **`32`** | **`34`** | **`34`** | `9` | `12` | exhaustive (`6,561`) |
| `b4_h1_1_1_1_1` | $(4, 1, 4, 5, 4)$ | `[1, 1, 1, 1]` | `16` / `52` / `64` | **`34`** | **`35`** | **`35`** | `7` | `12` | structured (`19,683`) |
| `b4_h1_2_1_1_1` | $(4, 1, 5, 6, 4)$ | `[2, 1, 1, 1]` | `16` / `53` / `66` | **`35`** | **`37`** | **`37`** | `7` | `12` | structured (`28,431`) |
| `b5_h0_1_1_1_1_1` | $(5, 0, 5, 5, 5)$ | `[1, 1, 1, 1, 1]` | `25` / `79` / `99` | **`50`** | **`52`** | **`52`** | `9` | `12` | structured (`161,051`) |

---

## Machine Verification (Lean 4 `v4.35.0` — Tables 4 & 5)

`lean/` contains the standalone, core-only Lean 4 package `OddFlatCircuitComplexity` (toolchain `leanprover/lean4:v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, zero `mathlib`, `"packages": []` in `lean/lake-manifest.json`, `11` submodules + `11`-line root `OddFlatCircuitComplexity.lean` = `12` `.lean` files, `38,178` lines total, **`0` compiler warnings**, `0` source `set_option` directives). Core carrier, cell, and straight-line DAG definitions are adapted from Companion Release 28 (`10.5281/zenodo.25371940`, `Secondary.lean`) with formerly private compilation helpers made public and adapted for modular reuse.

`lean/check_axioms.py` (schema `2.0`, stdin inspector via `lake env lean --stdin`, traversing `ci.getUsedConstantsAsSet` across both types and theorem bodies with per-entry originating-module and declaration-kind verification) produces `lean/axioms_summary.json` and `lean/AXIOMS_REPORT.txt`, auditing every package-origin constant across three nested populations:

- **`6,447` total package declarations (`4,942` theorems)**: `[]`: `1,538`, `[propext]`: `576`, `[Quot.sound]`: `2`, `[propext, Quot.sound]`: `4,331`.
- **`1,466` non-internal declarations (`678` theorems)** (`!isPrivateName && !Name.isInternal`): `[]`: `710`, `[propext]`: `191`, `[Quot.sound]`: `2`, `[propext, Quot.sound]`: `563`.
- **`887` curated public declarations (`481` theorems)**: `[]`: `376`, `[propext]`: `139`, `[Quot.sound]`: `1`, `[propext, Quot.sound]`: `371` (curated theorems: `[]`: `83`, `[propext]`: `116`, `[Quot.sound]`: `1`, `[propext, Quot.sound]`: `281`).
- **Kernel soundness, reachability & negative controls**: `0` violations under `{propext, Quot.sound}` (`0` `sorryAx`, `0` `Classical.choice`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` `unsafe`, `0` `opaque`, `0` custom `axiom`, `0` `extern`, `0` `implemented_by`, `0` source `set_option`), **`5,643` reachable package declarations** with **`0` logically reachable `partial` declarations** (`38` compiler-generated non-reachable `partial` helpers, `0` source `partial`), **`73` mapped headline theorems** (`all_mapped_are_theorems: true`, `l05_module_kind_verified: true`), **`36` supporting invariants**, and `6/6` elaboration-failing negative-control mutants (including `C_opt = 0` refutation).

| Lean Submodule | Lines | Total Decls | Non-Internal | Curated Public | Curated Theorems | Scope |
| --- | --- | --- | --- | --- | --- | --- |
| `OddFlatCircuitComplexity.Carrier` | `1,129` | `398` | `265` | `170` | `121` | `Mk`, `invP`, `meet`, `join`, `Mk.le`, `Word`, `embed`, `mergeMkMap`, `eraseMkMap` |
| `OddFlatCircuitComplexity.Cells` | `1,264` | `272` | `144` | `101` | `56` | `Cell`, `cellOfWord`, `disjointSupport`, `blockSize`, `mLen`, `hLen`, `repCoord` |
| `OddFlatCircuitComplexity.DagCore` | `837` | `249` | `167` | `124` | `55` | `Dag`, `Dag.IsLeafP`, `evalDag`, `IsExactGuardDag`, `compileDag`, boundary safety, `b = 0` impossibility |
| `OddFlatCircuitComplexity.TargetPruning` | `1,907` | `248` | `89` | `52` | `22` | Lemmas I1 (incl. strict size drop), I2 (`S = 2J - 1 + A + F_top`), I5 (`b(b - 1)` cross joins) |
| `OddFlatCircuitComplexity.UnrestrictedLower` | `3,217` | `389` | `154` | `78` | `45` | Lemmas I3, I4, I6 (occupied-block, neutral signed graph, `h = 0` & `b = 1` sharpenings) and Theorem I LB |
| `OddFlatCircuitComplexity.UnrestrictedUpper` | `1,969` | `231` | `36` | `17` | `10` | Matching `compileDag` constructions and complete exact Theorem I (`theorem_I_exact_unrestricted`) |
| `OddFlatCircuitComplexity.LeafPLower` | `1,962` | `199` | `64` | `24` | `16` | Lemmas J1, J2, J3 (separate-sign blocks, `b = 1` neutral filter, four oriented cross joins) |
| `OddFlatCircuitComplexity.LeafPUpper` | `4,430` | `657` | `52` | `17` | `15` | Constructions for `b = 1` and `b = 2, h = 0`, earlier `b >= 2` upper bounds, baseline Theorem J |
| `OddFlatCircuitComplexity.ConstantsAndRank` | `1,075` | `471` | `207` | `146` | `49` | Theorems K1 (rank monotonicity), K2 (`{bot, top}` elimination), K3 (`DagExt` invariance & `b = 2, h = 0` separation) |
| `OddFlatCircuitComplexity.LeafPExact` | `10,852` | `1,517` | `157` | `77` | `57` | Lemmas A & B, Theorems C, D, E, Constructions C1 & C2, Maximal N1, complete exact Theorem J (`theorem_J_complete_exact_leafP`) |
| `OddFlatCircuitComplexity.RankAndDepth` | `9,525` | `1,816` | `131` | `81` | `35` | C3 & Thm. F (`leaf-P`+$e$), Thm. G & auto-pruning (`Cor. 5.5`), Thm. H (`+3/+5/+8`, `C_opt >= 1`), parallel `leaf-P` (`+14`, `Thm. 6.5`) |
| **Total (`11` submodules + `11`-line root)** | **`38,178`** | **`6,447`** | **`1,466`** | **`887`** | **`481`** | **Strictly `{propext, Quot.sound}` (`0` warnings, `0` `Classical.choice`, `0` `set_option`, `73` mapped, `36` invariants)** |

---

## Finite Computational Verification & Pinned Digests (Table 6)

`src/verify_circuit_complexity.py` (pure Python 3 stdlib, deterministic, zero timing/host keys) generates and checks `data/circuit_complexity_verification.json` (schema `2.0`, status `PASS`):

- **Theorem I (Unrestricted DAGs)**: `23` exhaustive $R_k^n$ cases (`12,193` evaluations) + `24` structured state cases (`1,028,627` evaluations) across $b \in \{1, \dots, 5\}$, $h \in \{0, \dots, 3\}$, $k \in \{b, b + 1\}$ (including $b = 1, c_0 = 2, h = 1, k = 3$).
- **Theorem J & Constructions C1/C2 (`leaf-P` DAGs, `IsLeafP` strictly asserted)**: `24` exhaustive $R_k^n$ cases (`19,298` evaluations) + `28` structured state cases (`1,029,131` evaluations) across $b \in \{1, \dots, 5\}$, $h \in \{0, \dots, 3\}$, $k \in \{b, b + 1\}$ (including $b = 1, c_0 = 2, h = 1, k = 3$), plus `18` direct naive-split counterexamples (`Rem. 4.13`) across $k \in \{2, 3, 4\}$.
- **Maximal Negative Result N1**: `21` target-pruned signed cross-bucket audits (`3` on C2 for $b = 2, h = 1..3$ showing `2/2` single-join buckets; `18` on C1 for $b = 3..8, h = 0..1$ showing $b(b - 1)/b(b - 1)$ single-join buckets).
- **Theorems K, F (C3), G, H & Parallel `leaf-P`**: `60` degenerate $b = 0$ DAGs (`120` evaluations); `60` K2 $\{\bot, \top\}$-elimination DAGs (`3,500` exhaustive $M_1^n$ evaluations); `8` exact Theorem F / C3 boundary-safe `EOnly`+`IsLeafP` cases (`1,998` exhaustive evaluations, `11`/`12`/`14` at $m = 2/3/4$); `1,200` Theorem G bad words (`13,488` elementary orbit reductions, dynamic max $= 1 \le 1$ non-bottom image) plus $J \le (b + 1)^2 - 2$ across all `21` C1/C2 circuits; `16` Theorem H unrestricted parallel-depth cases (`12,986` exhaustive + `210,782` structured evaluations, max overheads `1 <= 3` at $b = 1$, `2 <= 5` mixed/$b = 2$, `3 <= 8` even); `16` parallel `leaf-P` cases (`12,986` exhaustive + `210,782` structured evaluations) + `8` skewed asymptotic cases ($c_0 = 1000, b = 40$, etc., max overhead `10 <= 14`, all target-pruned, with all $b(b - 1)$ singleton cross buckets in C1/C2 regimes $b \ge 3$ or $b = 2, h \ge 1$ and exact $(2, 2)$ multiplicities at $b = 2, h = 0$ per Lem. 4.6); exhaustive `C_opt >= 1` check at $b = c_0 = h = 1$ (`16` depth-1 functions, `19,584` depth-$\le 2$ size-$\le 3$ candidates exhausted, `0` exact guards, `9` exhaustive evaluations on the depth-3 witness); `264` formula-grid configurations (`0` gaps); and `20` paired benchmarks x `5` executed variants (`100/100` benchmark DAGs target-pruned, `228,166` evaluations/variant = `1,140,830` total benchmark evaluations).
- **Aggregate Totals**: `59,470` exhaustive $R_k^n$ evaluations, `2,479,322` structured state evaluations, and `140` boundary $\bot^n$ checks (`0` failures).

| Pinned Artifact | Size | SHA-256 |
| --- | --- | --- |
| `paper/odd_flat_circuit_complexity_v1_0.pdf` | `626,043` B (`44` pp.) | `105165922efb83ea903a06afdaa662166328be72b8afb2dc0ca3f41c1b8ee7f8` |
| `data/circuit_complexity_verification.json` | `72,035` B (`3,267` lines) | `c9b6cb1bcc13636a9a27a0a9f5a0afa2800e12d58f9511e3bf018105dc6cf9ea` |
| `lean/axioms_summary.json` | `14,228` B (`285` lines) | `9c77b6879d0631894d61e47de71e542d5bbff02ad91f13530bf379b98fc66264` |
| `lean/AXIOMS_REPORT.txt` | `47,648` B (`647` lines) | `5717981636a7767efa97a7d5cde9a3675a14a83fdaae4c8da547ccdc2e64abd6` |

---

## Reproduction Commands

Run from the repository root (requires Lean `v4.35.0` via `elan`, Python $\ge 3.10$, and TeX Live / Poppler utilities for PDF verification):

```bash
# 1. Build standalone core-only Lean 4 formalization and verify schema-2.0 kernel axiom audit
cd lean && lake build && cd ..
python -B -X utf8 lean/check_axioms.py --check --strict-bytes

# 2. Verify deterministic Python circuit-complexity ledger (byte-for-byte parity)
python -B -X utf8 src/verify_circuit_complexity.py --check

# 3. Run independent full release gate (replay + PDF + Lean + metadata) and pytest suite
python -B -X utf8 src/verify_release29_gate.py --require-pdf --require-lean --require-metadata
python -B -X utf8 -m pytest -p no:cacheprovider -q tests

# 4. Verify positional manuscript number gate (80/80 mutations) and deterministic dual LaTeX build
python -B -X utf8 paper/verify_paper_numbers.py --mutation-test
python -B -X utf8 paper/build_paper.py --check-only --skip-lint
```

---

## Companion & Classical References

- **Continued predecessor (`R-#28`, `v1.0.0`):** W. C. Yang, *Raw-Leaf Formula Complexity of Exact Guards on Odd Flat Carriers*, [`10.5281/zenodo.25371940`](https://doi.org/10.5281/zenodo.25371940) (concept [`10.5281/zenodo.25371939`](https://doi.org/10.5281/zenodo.25371939), [`ycmath/odd-flat-guard-complexity`](https://github.com/ycmath/odd-flat-guard-complexity)).
- **`R-#24` (`v1.0.1`):** W. C. Yang, *Exact Clone Counting on Odd Flat Carriers and the Covering One-Hot Law*, [`10.5281/zenodo.25265560`](https://doi.org/10.5281/zenodo.25265560).
- **`R-#20` (`v1.0.0`):** W. C. Yang, *Direct All-Strata Normal Form, Exact Counting, and the Odd Flat Carrier Assembly Theorem*, [`10.5281/zenodo.25179277`](https://doi.org/10.5281/zenodo.25179277) (concept [`10.5281/zenodo.25179276`](https://doi.org/10.5281/zenodo.25179276)).
- **`R-#14` (`v1.0`):** W. C. Yang, *The One-Hot Law and the Assembly Dichotomy on Odd Flat Carriers*, [`10.5281/zenodo.22069704`](https://doi.org/10.5281/zenodo.22069704).
- **`R-#13` (`v1.0`):** W. C. Yang, *Clone Counting on Flat Carriers: Corrections and the Per-Signature Theory*, [`10.5281/zenodo.21887403`](https://doi.org/10.5281/zenodo.21887403).
- **`R-#7` (`v1.0.1`):** W. C. Yang, *Exact Selector Counting on the Odd Flat Carrier: Refutation of the Linear Routing Law and the Count 103,275*, [`10.5281/zenodo.21868044`](https://doi.org/10.5281/zenodo.21868044).
- **`R-#6` (`v1.0`):** W. C. Yang, *The Resolved-Face Crown of the Dual-Rail Carrier: Self-Dual Completeness, the Exact Count, and One-Constant Completion*, [`10.5281/zenodo.21866741`](https://doi.org/10.5281/zenodo.21866741).
- **`R-#3` (Paper I):** W. C. Yang, *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry*, [`10.5281/zenodo.21800031`](https://doi.org/10.5281/zenodo.21800031).
- **Classical universal algebra:** E. L. Post (1941), [`10.1515/9781400882366`](https://doi.org/10.1515/9781400882366); I. G. Rosenberg (1970), [`10.1002/mana.19700440120`](https://doi.org/10.1002/mana.19700440120); K. A. Baker and A. F. Pixley (1975), [`10.1007/BF01187059`](https://doi.org/10.1007/BF01187059).

---

## License & Citation

- **Code, Lean 4 formalization, tests, and JSON data** (`src/`, `lean/`, `tests/`, `data/`): [Apache License 2.0](LICENSE) (`Apache-2.0`).
- **Companion manuscript and prose** (`paper/`, `README.md`): [Creative Commons Attribution 4.0 International](LICENSE-text) (`CC BY 4.0`).

```bibtex
@misc{Yang2026R29,
  author       = {Won Chul Yang},
  title        = {Exact Straight-Line Circuit Complexity of Guards on Odd Flat Carriers},
  year         = {2026},
  month        = dec,
  howpublished = {Dual-Rail Carrier Program, Companion Release 29, version 1.0.0},
  url          = {https://github.com/ycmath/odd-flat-circuit-complexity/releases/tag/v1.0.0}
}
```
