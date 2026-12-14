# ***Caution***

The current version of the arXiv paper has flaws.
We will update it soon.

# Heine-Borel Theorem for Cuts

This repository contains formalization in Rocq (Coq) of intuitionistic proofs of the following propositions, both in an impredicative style and in a predicative style (see [Files](#files)):

A set $L$ of rational numbers $\mathbb{Q}$ is called a *lowercut* if
- $\forall a,b : \mathbb{Q}, a < b \land b \in L \to a \in L$.
- $\forall a : \mathbb{Q}, a \in L \to \exists b : \mathbb{Q}, a < b \land b \in L$.
 
Symmetrically, a set $U$ is called an *uppercut* if
- $\forall a,b : \mathbb{Q}, a < b \land a \in U \to b \in U$.
- $\forall b : \mathbb{Q}, b \in U \to \exists a : \mathbb{Q}, a < b \land a \in U$.
 

For a lowercut $L$ and an uppercut $U$, we write
- $\overline{L} := \Set{b : \mathbb{Q} \mid \forall a : \mathbb{Q}, a < b \to a \in L}$,
- $\overline{U} := \Set{a : \mathbb{Q} \mid \forall b : \mathbb{Q}, a < b \to b \in U}$.

Let $a, b \in \mathbb{Q}$ be a pair of rational numbers and let $(q_i, r_i)_{i\in \iota}$ be an indexed family of pairs of rational numbers. 
1. We assume that, for any lowercut $L$, if $q_i \in L \to r_i \in \overline{L}$ for all $i\in\iota$, then $a \in \overline{L}\to b \in L$. Then, there exists a finite subset of indices $i_0, \ldots, i_{n-1} \in \iota$ such that, for any lowercut $L$, if $q_i \in L \to r_i \in \overline{L}$ for all $i=i_0,\ldots, i_{n-1}$, then $a \in \overline{L}\to b \in L$.
2. The assumption in the above proposition is equivalent to the condition that, for any uppercut $U$, if $r_i \in U \to q_i \in \overline{U}$ for all $i\in\iota$, then $b \in \overline{U} \to a \in U$.

Moreover, the following contraposed form (Theorem 41 of the paper) is formalized as `HeineBorel_Contraposed`:

> A *cut* is a pair $x = (L, U)$ of a lowercut $L$ and an uppercut $U$ such that $\forall a, b : \mathbb{Q},\, a \in L \land b \in U \to a < b$.
> Assume that, for any finite subset of indices $i_0, \ldots, i_{n-1} \in \iota$, the closed interval $[a,b]_{\mathrm{cut}}$ is not included in the multiplicative union of $(q_{i_k}, r_{i_k})_{\mathrm{cut}}$.
> Then there exists a cut $x = (L, U)$ such that $a \in \overline{L}$, $b \in \overline{U}$, and, for all $i \in \iota$, $q_i \in L \to r_i \in \overline{L}$ and $r_i \in U \to q_i \in \overline{U}$.

Note that the above assumption is classically equivalent to the condition that open intervals $(q_i, r_i)$ cover the closed interval $[a,b]$.
Thus, the first proposition is classically equivalent to the Heine-Borel theorem for closed intervals.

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
  $\{c \mid \exists d,\, c<d \land \exists n, F,\, [a,d]_{\mathrm{cut}} \subseteq \bigoplus_{i:[n]}(q_{F(i)},r_{F(i)})_{\mathrm{cut}}\}$
  (`MaxCoveredEndLowerCut`) and its symmetric uppercut (`MaxCoveredEndUpperCut`), which quantify over cuts.
- [`Rocq/CutsHeineBorel_Predicative.v`](Rocq/CutsHeineBorel_Predicative.v):
  the predicative formalization. A universe `u` is fixed and every proposition is a `u`-small type (`Type@{u}`, with `*`, `+`, `{x & P x}`, `Empty_set` for $\land$, $\lor$, $\exists$, $\bot$), so that the predicativity is checked by the type checker.
  The proofs use the relation
  $R(c,d) := d < c \lor \exists n, F : [n+1] \to \iota,\, q_{F(0)} < c \land (\forall i : [n],\, q_{F(i+1)} < r_{F(i)}) \land d < r_{F(n)}$
  (`ChainR`), which quantifies only over natural numbers, indices and rational numbers.
  The file also checks (by a `Fail` command) that the impredicative definition of the lowercut is rejected with a universe inconsistency.

To compile: `cd Rocq && coqc -R . CutsHeineBorel CutsHeineBorel_Impredicative.v && coqc -R . CutsHeineBorel CutsHeineBorel_Predicative.v`.
