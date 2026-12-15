# Minimum voltage-denominator readings

**Letin Cervis**

Let $L$ be a symmetric integer $d\times d$ matrix with $T=\det L>0$. For every integer current vector $b$, let $v=L^{-1}b$ over $\mathbb Q$. The total energy is $b^\mathsf Tv$, without a factor of $1/2$. A reading is a fixed integer linear form $c^\mathsf Tv$, chosen in advance and independent of $b$.

A set of readings succeeds if, for every $b$, the least common multiple of the reduced denominators of the energy and the readings equals the least common multiple of the coordinate denominators of $v$. This is a denominator recovery problem, not recovery of the entire voltage vector.

For $p\mid T$, let $K_p=\ker(L\bmod p)$ and $r_p=\dim K_p$. For $x\in K_p$, put $Q_p(x)=\tilde x^\mathsf T L\tilde x/p\bmod p$, where $\tilde x$ is any integer lift. Let $\alpha_p$ be the largest dimension of a subspace of $K_p$ on which $Q_p$ vanishes only at zero. The exact minimum number of readings is
$
  k_{\min}=\max_{p\mid T}(r_p-\alpha_p),
$
with empty maximum zero. The matrix statement applies to the grounded Laplacian of a connected undirected graph, whose determinant is positive by the matrix-tree theorem. The graph-to-matrix instantiation is not a separate Lean theorem in this repository.

## Check the proof

Install [elan](https://github.com/leanprover/elan), then run from this directory:

~~~sh
lake exe cache get
lake build
lake env lean VoltageDenominator.lean
~~~

The Lean toolchain and Mathlib revision are pinned. The exported theorem is `VoltageDenominator.a4_voltage_denominator`, with both directions of optimality expressed by `IsLeast`. The last command prints the theorem's axiom dependencies.

## Article

The source is `article.tex`. Build it with `latexmk -pdf article.tex`.

## Verification result

The complete theorem was checked with Lean 4.35.0 and the pinned Mathlib revision. Lean reported only `propext`, `Classical.choice`, and `Quot.sound`; no proof placeholders or additional axioms are used.
