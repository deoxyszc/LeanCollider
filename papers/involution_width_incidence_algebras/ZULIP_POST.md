# Lean Zulip Post Draft (`#Machine Learning for Theorem Proving` or `#maths`)

**Suggested Topic Title**:
`[Pure Mathlib 4] Exact involution width of poset incidence algebras (char ≠ 2, char = 2, bipartite Hasse, and semiprimary algebras)`

---

Hi everyone,

I would like to share a self-contained Lean 4 / Mathlib 4 formalization of a family of results on the **involution width of poset incidence algebras $I(P, R)$**, autonomously discovered and iteratively strengthened by an AI-assisted forward discovery pipeline ([LeanCollider](https://github.com/deoxyszc/LeanCollider)). I would greatly appreciate any sanity checks on **statement alignment** and **literature novelty** from combinatorics / linear algebra / ring theory experts.

### Core Definitions (5 lines, pure Mathlib 4)
- `IncidenceAlgebra R P`: $P \times P$ matrices over a unital ring $R$ supported on $x \le y$, with convolution multiplication.
- `IsProdInvolutions U k`: $U = A_1 \cdots A_k$ with each $A_i \in I(P, R)$ satisfying $A_i^2 = 1$.
- `zeta R P`: $1$ on $x \le y$ and $0$ otherwise.

### Main Machine-Verified Results (0 `sorry`, `[propext, Classical.choice, Quot.sound]` only)
1. **Exact extremal height functions in both characteristics** (`CharTwoExtremal.lean`): For every $h \ge 2$, across all finite posets of height $\le h$:
   - over any field $K$ ($\operatorname{char} K \neq 2$), the worst-case involution width of elements with $U(x,x)^2 = 1$ is **exactly $1 + \lceil\log_2 h\rceil$**;
   - over any nontrivial characteristic-$2$ ring without zero divisors, the worst-case involution width of unit-diagonal elements is **exactly $\lceil\log_2 h\rceil$** (via a square-zero covering-path coloring obstruction + Harner–Entringer).
   Both sharp bounds are attained simultaneously by $\zeta_P$ on the same poset (existence also follows from Trotter–Wang 2013, Thm. 2.7; we give a self-contained recursive `ZykovPoset`).
2. **Bipartite Hasse unboundedness via bottleneck rank** (`BipartiteBottleneck.lean` & `CharTwoExtremal.lean`): Even though $k \ge 1 + \lceil\log_2 \chi(H(P))\rceil$ in $\operatorname{char} \neq 2$, fixing $\chi(H(P)) = 2$ does **not** bound involution width: for every $k \ge 1$, there is a finite poset $P$ with bipartite Hasse graph and height $\le 2^k + 1$ whose $\zeta_P$ requires $> k$ involutions (via a bottleneck outer-product rank bound).
3. **Complete classification for semiprimary / finite-dimensional algebras & exact width 4** (`NoncommutativeDichotomy.lean` & `SemiprimaryExactFour.lean`): Over any field $K$, a nontrivial finite-dimensional $K$-algebra $A$ (or any nontrivial semiprimary $K$-algebra over an infinite field) has uniformly bounded involution width on $I_1(P, A)$ across all finite posets **iff** $A$ is infinite and admits no ring homomorphism $A \to D$ to a division ring **iff** width is uniformly $\le 6$ ($\le 4$ for even matrix blocks, using de Seguins Pazzis 2019 Prop. 3.7 / Peirce-block Sylvester elimination). In particular, over $\mathbb{Q}$ width is unbounded, whereas over $M_2(\mathbb{Q})$ (and $M_2(\mathbb{Q}[X])$) **4 involutions suffice for every finite poset and 3 do not suffice** (via a determinant-free $M_2(D)$ 3-involution rigidity lemma forcing a 12-coloring of $H(P)$). Every nontrivial finite unital ring has unbounded width (via an all-characteristic cyclic-trace 2-path obstruction + Wedderburn–Artin).

### Code & Preprint
- **Standalone pure Mathlib 4 Lake package** (4 modules + `IncidenceInvolution.lean` axiom audit, zero external dependencies):
  `https://github.com/deoxyszc/LeanCollider/tree/main/papers/involution_width_incidence_algebras/lean`
- **LaTeX manuscript (`amsart`) & PDF**:
  `https://github.com/deoxyszc/LeanCollider/blob/main/papers/involution_width_incidence_algebras/main.tex`
  (`main.pdf` in the same folder)

### Closest Prior Literature Checked
- Gustafson–Halmos–Radjavi (LAA 1976), Słowik (LAA 2013), Hou–Li–Zheng (LAA 2017) & Hou (Corrigendum, LAA 2020), de Seguins Pazzis (J. Algebra 2019, Prop. 3.7), Bien–Dung–Ha–Son (LAA 2023), Harner–Entringer (JCTB 1972), Trotter–Wang (Order 2013, Thm. 2.7).

**Questions for the community**:
1. Are the characteristic-$2$ covering-path obstruction, the bipartite bottleneck-rank counterexample, or the semiprimary/finite-ring dichotomy already known in the literature (perhaps under different terminology)?
2. Any feedback on the Lean statement alignment or packaging before submitting to arXiv / LAA?

Thanks in advance!
