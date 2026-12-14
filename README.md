# ***Caution***

The current version of the arXiv paper has flaws.
We will update it soon.

# Heine-Borel Theorem for Cuts

This repository contains formalization in Rocq (Coq) of intuitionistic proofs (without the law of excluded middle) of the following propositions, both in an impredicative style and in a predicative style (see [Files](#files)).

## Lowercuts and uppercuts

A set $`L`$ of rational numbers is called a *lowercut* if
- it is a lower set: $`\forall a,b \in \mathbb{Q},\ a < b \land b \in L \to a \in L`$, and
- it is upwards-open: $`\forall a \in \mathbb{Q},\ a \in L \to \exists b \in \mathbb{Q},\ a < b \land b \in L`$.

Symmetrically, a set $`U`$ of rational numbers is called an *uppercut* if
- it is an upper set: $`\forall a,b \in \mathbb{Q},\ a < b \land a \in U \to b \in U`$, and
- it is downwards-open: $`\forall b \in \mathbb{Q},\ b \in U \to \exists a \in \mathbb{Q},\ a < b \land a \in U`$.

For a lowercut $`L`$ and an uppercut $`U`$, we write

```math
\overline{L} := \lbrace b \in \mathbb{Q} \mid \forall a \in \mathbb{Q},\ a < b \to a \in L \rbrace,
\qquad
\overline{U} := \lbrace a \in \mathbb{Q} \mid \forall b \in \mathbb{Q},\ a < b \to b \in U \rbrace.
```

*Intuition.* Classically, a lowercut $`L`$ is the same as an extended real number $`x = \sup L \in [-\infty, +\infty]`$, and

```math
q \in L \iff q < x, \qquad q \in \overline{L} \iff q \le x .
```

Similarly, an uppercut $`U`$ corresponds to $`y = \inf U`$, with $`q \in U \iff y < q`$ and $`q \in \overline{U} \iff y \le q`$.
Intuitionistically, lowercuts and uppercuts are different notions (they are also called *extended lower reals* and *extended upper reals*), and the order relations above are not decidable.

## Heine-Borel theorem for lowercuts and uppercuts

Throughout, let $`a, b \in \mathbb{Q}`$ and let $`(q_i, r_i)_{i \in \iota}`$ be a family of pairs of rational numbers indexed by an arbitrary type $`\iota`$.
Consider the following two conditions.

- **CovL**: for any lowercut $`L`$, if $`q_i \in L \to r_i \in \overline{L}`$ for all $`i \in \iota`$, then $`a \in \overline{L} \to b \in L`$.
- **CovU**: for any uppercut $`U`$, if $`r_i \in U \to q_i \in \overline{U}`$ for all $`i \in \iota`$, then $`b \in \overline{U} \to a \in U`$.

*Intuition.* Read **CovL** classically with $`x = \sup L`$:
the hypothesis $`q_i \in L \to r_i \in \overline{L}`$ means $`q_i < x \to r_i \le x`$, i.e., $`x \notin (q_i, r_i)`$;
the conclusion $`a \in \overline{L} \to b \in L`$ means $`a \le x \to b < x`$, i.e., $`x \notin [a, b]`$.
So **CovL** says that every point outside all the open intervals $`(q_i, r_i)`$ is outside $`[a,b]`$; that is, the open intervals $`(q_i, r_i)`$ cover the closed interval $`[a,b]`$.
The same holds for **CovU**.

**Proposition 1** (Heine-Borel theorem for lowercuts; `HeineBorel_LowerCut`).
If **CovL** holds, then there exist finitely many indices $`i_0, \ldots, i_{n-1} \in \iota`$ such that **CovL** holds for the subfamily $`(q_{i_k}, r_{i_k})_{k < n}`$.

By the intuition above, Proposition 1 is classically equivalent to the Heine-Borel theorem for closed intervals.
The symmetric statement for uppercuts is also proved (`HeineBorel_UpperCut`).

**Proposition 2** (`UpperCut_Covering_of_LowerCut_Covering`, `LowerCut_Covering_of_UpperCut_Covering`).
**CovL** and **CovU** are equivalent.

The same results for inhabited lowercuts and uppercuts (*lower reals* and *upper reals*) are also proved (`HeineBorel_LR`, `HeineBorel_UR`).

## Cuts and the contraposed Heine-Borel theorem

A *cut* is a pair $`x = (L, U)`$ of a lowercut $`L`$ and an uppercut $`U`$ such that $`\forall p, q \in \mathbb{Q},\ p \in L \land q \in U \to p < q`$.
For a cut $`x = (L, U)`$ and $`q \in \mathbb{Q}`$, we write

```math
q < x :\iff q \in L, \qquad q \le x :\iff q \in \overline{L}, \qquad x < q :\iff q \in U, \qquad x \le q :\iff q \in \overline{U}.
```

Classically, a cut is a (possibly degenerate) closed interval $`[\sup L, \inf U]`$ of extended real numbers.

Since a statement and its negation are not complementary in intuitionistic logic, we use *complemented subsets*:
a complemented subset of a type $`X`$ is a pair $`S = (S^+, S^-)`$ of subsets of $`X`$ such that $`S^+ \cap S^- = \emptyset`$.
Think of $`S^+`$ as the points that are certainly in $`S`$, and of $`S^-`$ as the points that are certainly not in $`S`$.

- *Inclusion*: $`S \subseteq T`$ means $`S^+ \subseteq T^+`$ and $`T^- \subseteq S^-`$.
- *Multiplicative union*:
  ```math
  S \oplus T := \bigl( \lbrace x \mid (x \in S^- \to x \in T^+) \land (x \in T^- \to x \in S^+) \rbrace,\ S^- \cap T^- \bigr).
  ```
  The multiplicative union of a finite family is defined by iteration, starting from the empty complemented subset $`(\emptyset, X)`$.
- *Intervals of cuts*:
  ```math
  \begin{aligned}
  [a,b]_{\mathrm{cut}} &:= \bigl( \lbrace x \mid a \le x \land x \le b \rbrace,\ \lbrace x \mid (a \le x \to b < x) \land (x \le b \to x < a) \rbrace \bigr),\\
  (a,b)_{\mathrm{cut}} &:= \bigl( \lbrace x \mid a < x \land x < b \rbrace,\ \lbrace x \mid (a < x \to b \le x) \land (x < b \to x \le a) \rbrace \bigr).
  \end{aligned}
  ```

**Proposition 3** (`HeineBorelL`).
If **CovL** holds, then there exist finitely many indices $`i_0, \ldots, i_{n-1} \in \iota`$ such that

```math
[a,b]_{\mathrm{cut}} \subseteq (q_{i_0}, r_{i_0})_{\mathrm{cut}} \oplus \cdots \oplus (q_{i_{n-1}}, r_{i_{n-1}})_{\mathrm{cut}} .
```

Proposition 1 and the implication from **CovL** to **CovU** are derived from Proposition 3.

**Proposition 4** (Contraposed Heine-Borel theorem for cuts; `HeineBorel_Contraposed`).
Assume that, for any finitely many indices $`i_0, \ldots, i_{n-1} \in \iota`$,

```math
\lnot \left( [a,b]_{\mathrm{cut}} \subseteq (q_{i_0}, r_{i_0})_{\mathrm{cut}} \oplus \cdots \oplus (q_{i_{n-1}}, r_{i_{n-1}})_{\mathrm{cut}} \right).
```

Then there exists a cut $`x`$ such that $`x \in [a,b]_{\mathrm{cut}}^+`$ and $`x \in (q_i, r_i)_{\mathrm{cut}}^-`$ for all $`i \in \iota`$; explicitly,

```math
a \le x, \qquad x \le b, \qquad \text{and} \qquad (q_i < x \to r_i \le x) \land (x < r_i \to x \le q_i) \ \text{ for all } i \in \iota .
```

Classically, Proposition 4 says that if no finite subfamily of the open intervals $`(q_i, r_i)`$ covers $`[a,b]`$, then some point of $`[a,b]`$ is covered by none of them; this is the contrapositive of the Heine-Borel theorem.
The cut $`x`$ is constructed explicitly in the proof.

## Citation
```
@misc{kasaura2026compactnessconstructivemathematicsaffine,
      title={Compactness in Constructive Mathematics via Affine Logic}, 
      author={Kazumi Kasaura},
      year={2026},
      eprint={2602.19003},
      archivePrefix={arXiv},
      primaryClass={math.LO},
      url={https://arxiv.org/abs/2602.19003}, 
}
```

## Files

- [`Rocq/CutsHeineBorel_Impredicative.v`](Rocq/CutsHeineBorel_Impredicative.v):
  the impredicative formalization. Propositions are in `Prop`, and the proofs use the lowercut

  ```math
  \lbrace c \in \mathbb{Q} \mid \exists d,\ c < d \land \exists i_0, \ldots, i_{n-1},\ [a,d]_{\mathrm{cut}} \subseteq (q_{i_0}, r_{i_0})_{\mathrm{cut}} \oplus \cdots \oplus (q_{i_{n-1}}, r_{i_{n-1}})_{\mathrm{cut}} \rbrace
  ```

  (`MaxCoveredEndLowerCut`) and its symmetric uppercut (`MaxCoveredEndUpperCut`).
  These definitions quantify over all cuts (inside $`\subseteq`$), so they rely on the impredicativity of `Prop`.
- [`Rocq/CutsHeineBorel_Predicative.v`](Rocq/CutsHeineBorel_Predicative.v):
  the predicative formalization. A universe `u` is fixed and every proposition is a `u`-small type (`Type@{u}`, with `*`, `+`, `{x & P x}`, `Empty_set` for $`\land`$, $`\lor`$, $`\exists`$, $`\bot`$), so that predicativity is enforced by the type checker.
  The proofs use the relation (`ChainR`)

  ```math
  R(c,d) := d < c \ \lor\ \exists i_0, \ldots, i_n \in \iota,\ q_{i_0} < c \land \bigl(\forall k < n,\ q_{i_{k+1}} < r_{i_k}\bigr) \land d < r_{i_n},
  ```

  which quantifies only over natural numbers, indices and rational numbers, together with the lowercut $`\lbrace c \mid R(a,c) \rbrace`$ and the uppercut $`\lbrace c \mid R(c,b) \rbrace`$.

To compile:
```
cd Rocq
coqc -R . CutsHeineBorel CutsHeineBorel_Impredicative.v
coqc -R . CutsHeineBorel CutsHeineBorel_Predicative.v
```
