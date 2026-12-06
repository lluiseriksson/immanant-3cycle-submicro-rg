# Sub-Microscopic 3-Cycle Renormalization-Group Self-Similarity, Universal $\mathbb{Z}_3$-Symmetry Obstructions, and Quantitative Rouché Thresholds for Signed Immanant Matching Polynomials

**Author:** Lluis Eriksson (`editor@airr.science`)  
**Licenses:** `MIT` (code, Lean 4 formalization, certificates) · `CC-BY-4.0` (manuscript, figures)  
**Companion AIRR Records:** [`ARR-2026-7ZD86H248892ZVHX`](https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/) (resolving `OP1` in full generality and quantitative `OP2`) & [`ARR-2026-53120VGD659Z9V4G`](https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/) (Open Problem 8.1)  
**Verification:** Lean 4.36.0 (`28` audited constructive theorems, `-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0 grind`) · AST-pure zero-float exact-$\mathbb{Q}$ Python (`16/16` certificates `C01–C16` + SHA-256 `MANIFEST.json`) · `64` adversarial `pytest` checks · 3 publication figures (300 DPI) · `pdflatex` manuscript.

---

## Core Results

1. **Exact Staircase $3$-Cycle Character Law & Universal $2$-Core Factorization (Theorem 1):**
   - For every partition $\mu \vdash a$ with $2$-core $\delta_r$ ($r \ge 0$, $c(r) = \binom{r+1}{2}$) and $2$-weight $v = (a - c(r))/2$, removing $v$ dominoes first in Murnaghan–Nakayama cancels the Littlewood $2$-sign and quotient multiplicity identically:
     $$\frac{\chi^\mu(3^j, 2^v, 1^{c(r)-3j})}{\chi^\mu(2^v, 1^{c(r)})} = \frac{\chi^{\delta_r}(3^j, 1^{c(r)-3j})}{f^{\delta_r}} \qquad \big(0 \le j \le \lfloor c(r)/3 \rfloor\big).$$
   - For every $r \ge 2$, $\frac{\chi^{\delta_r}(3, 1^{c(r)-3})}{f^{\delta_r}} = -\frac{1}{2c(r) - 4} = -\frac{1}{r^2 + r - 4} < 0$, yielding exact leading $3$-cycle power sum $C_2(\delta_r) = \frac{c(r)(c(r)-1)}{3} \ge 2$.

2. **Universal Sub-Microscopic $3$-Cycle RG Self-Similarity at Scale $s^{-5/3}$ & $\mathbb{Z}_3$-Symmetry Obstruction (Theorem 2 — Resolving `OP1`):**
   - Via the **Transposition-Graph Excess Dichotomy** ($3e_i - 2V_i = -1$ iff isolated $2$-cycle, $=0$ iff isolated $3$-cycle, $\ge +1$ for all other connected components) and the $2$-weight cap $N_{(2\text{-cycles})} \le v$, zooming into $z = \frac{4}{s} + \frac{4\xi}{s^{5/3}}$ for ANY oriented $2$-quotient $(\mu, \nu)$ whose $\mu$ has $2$-core $\delta_r$ ($r \ge 2$) converges uniformly on compact subsets of $\mathbb{C}$ to the universal $2$-quotient-invariant $3$-cycle hypergraph polynomial:
     $$\Psi_{\delta_r}^{(3)}(\xi) = \sum_{j=0}^{\lfloor c(r)/3\rfloor} \frac{2^j c(r)!}{3^j j! (c(r)-3j)!}\frac{\chi^{\delta_r}(3^j, 1^{c(r)-3j})}{f^{\delta_r}}\,\xi^{c(r)-3j} = \xi^{c(r)} - C_2(\delta_r)\,\xi^{c(r)-3} + \dots$$
   - Since $e_1 = e_2 = 0$ forces $\sum \xi_i^2 = 0$ while $e_3 = -C_2(\delta_r) \neq 0$, $\Psi_{\delta_r}^{(3)}(\xi)$ has non-real $\mathbb{Z}_3$-symmetric root orbits, disproving universal real-rootedness of $\lambda(s;\mu,\nu)$ for all sufficiently large $s$ — unconditionally for **every** $\mu$ with $r(\mu) \ge 2$!

3. **Explicit Elementary Quantitative Rouché Threshold $S_0(w) = 4w^2 \cdot 9^w$ (Theorem 3 — Resolving Quantitative `OP2`):**
   - Purely algebraic reciprocal product-telescoping (zero transcendental functions, fully mechanized in Lean 4.36.0) proves that for every $w \ge 1$, every $(\mu, \nu)$ with $b = |\nu| \ge 1$, and every $s \ge 4w^2 \cdot 9^w$ (sharpened to $4w^2 (9/7)^a 9^b$), $Q_{\lambda(s;\mu,\nu)}(z)$ has $b$ roots inside $|z + 8/S| < 2/S$ ($\operatorname{Re}(z) < 0$).

4. **Complete Large-$s$ Asymptotic Classification for All $w \le 12$ (Theorem 4):**
   - Exhaustive zero-float multiplicity-aware Sturm census of $\mu_{K_w}^\mu(u)$ across all `271` partitions of $1 \le w \le 12$ confirms that $\mu_{K_w}^\mu(u)$ is real-rooted iff $\mu = \lambda_{r,v}$ (`23/271`, zero non-staircase exceptions), establishing the complete large-$s$ asymptotic converse of Open Problem 8.1 across ALL oriented $2$-quotients of weight $1 \le w \le 12$ (`0` unresolved!).

## Reproducing All Artifacts

```bash
lean -DwarningAsError=true lean/Immanant3CycleRG.lean
python3 verify_immanant_3cycle_rg.py
pytest -v tests/test_adversarial.py
python3 scripts/generate_figures.py
```
