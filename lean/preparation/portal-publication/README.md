# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Matching to a paving matroid with mixed-sign ground sets (Aliabadi–Zerbib, Question 2.12)

## Original statement

    Let $(G,+)$ be an abelian group with identity $0$. Let $M,N$ be finite loopless matroids with ground sets $E(M),E(N)\subseteq G$ and common rank $n>0$. Suppose $N$ is paving and
    $$
    |E(M)|=|E(N)|=n+1<p(G).
    $$
    Here $p(G)$ denotes the least cardinality of a nonzero subgroup of $G$, so the strict inequality means that every nonzero subgroup has more than $n+1$ elements.
    
    Put $S=E(M)+E(N)$ and $D=E(M)\cup E(N)\cup S\cup\{0\}$. Assume there is a total order $\preceq$ on $D$ compatible with addition in the sense described below, such that each of $E(M)$ and $E(N)$ contains at least one positive element and at least one negative element. Assume also that
    $$
    \max_{\preceq} E(M)\notin S.
    $$
    Must $M$ be matched to $N$? Equivalently, for every ordered basis $(a_1,\ldots,a_n)$ of $M$, must there exist an ordered basis $(b_1,\ldots,b_n)$ of $N$ satisfying
    $$
    a_i+b_i\notin E(M)\qquad(1\le i\le n)?
    $$

## Source or original work

    Mohsen Aliabadi and Shira Zerbib, Matchings in matroids over abelian groups, arXiv:2202.07719v3, 13 February 2024, Section 2, Question 2.12 on page 6, referring to Theorem 2.11 on pages 5–6. See Section 1.2 and Definition 1.3 on page 2, and Section 3.4 on page 10 for the order and sign conventions. Journal of Algebraic Combinatorics (2024), DOI 10.1007/s10801-024-01308-z.

## Definitions and assumptions

    A finite matroid is loopless if each singleton in its ground set is independent. A matroid of rank $n$ is paving if every $(n-1)$-element subset of its ground set is independent. The sumset is $S=\{a+b:a\in E(M),\,b\in E(N)\}$.
    
    An order on $D$ is compatible with addition if $a\preceq b$ implies $a+c\preceq b+c$ whenever $a,b,c\in D$ and both translated elements belong to $D$. Write $a\prec b$ if $a\preceq b$ and $a\ne b$. Positive and negative elements satisfy $0\prec a$ and $a\prec 0$, respectively. The maximum condition means that some $x\in E(M)$ satisfies $a\preceq x$ for every $a\in E(M)$ and $x\notin S$.
    
    Question 2.12 asks for the mixed-sign version of Theorem 2.11, keeping its other hypotheses, including the maximum condition. A matching of the matroids means the ordered-basis matching condition of Definition 1.3 for every source basis.
