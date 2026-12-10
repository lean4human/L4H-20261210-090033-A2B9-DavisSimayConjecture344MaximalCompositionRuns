# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Davis–Simay Conjecture 3.44 on maximal runs in integer compositions

## Original statement

    Let $R(n,k,\ell)$ be the total number of occurrences of maximal runs of exactly $\ell$ consecutive parts equal to $k$ over all ordered compositions of $n$. A composition contributes once for each such occurrence. Is the following identity true for every nonnegative integer $n$ and all positive integers $k$ and $\ell$?
    
    $$
    R(n,k,\ell)=a(1,n-k\ell)-2a\bigl(1,n-(\ell+1)k\bigr)+a\bigl(1,n-(\ell+2)k\bigr).
    $$

## Source or original work

    Robert Davis and Greg Simay, Further Combinatorics and Applications of Two-Toned Tilings, arXiv:2001.11089v1 (29 January 2020). §3.5, Conjecture 3.44, printed and PDF p. 16. The run definition and negative-index convention are on p. 15 before and in Proposition 3.40. Definition 1.1 on p. 1 defines a(1,m).

## Definitions and assumptions

    An ordered composition of $n$ is a list of positive integers with sum $n$. The empty list is the unique composition of $0$. A marked block of $\ell$ parts equal to $k$ is maximal if any part immediately before it differs from $k$ and any part immediately after it also differs from $k$.
    
    For $m\ge 0$, $a(1,m)$ counts tilings of a row of $m+1$ cells by exactly one red tile of length $1$ and white tiles of arbitrary positive integer lengths. In particular $a(1,0)=1$. For $m<0$, set $a(1,m)=0$. The three residual indices are taken in the integers.
