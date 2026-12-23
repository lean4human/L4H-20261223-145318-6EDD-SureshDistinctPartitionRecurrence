# Counting completions of a distinct partition with a prime sum plus product

## Original statement

Fix an integer $n\ge1$. For integers $r,k\ge0$ and $p\ge1$, let $C_n(r,k,p)$ count the partitions of $r$ into distinct positive parts at most $k$ for which $n+p\prod_{x\in\lambda}x$ is prime, where $\lambda$ denotes the partition. The empty partition has product $1$.

The shared counting rule applies to all these states, including states unreachable from the initial call. Write $I(v)$ for one if $v$ is prime and zero otherwise.

$$C_n(0,k,p)=I(n+p).$$

$$C_n(r,k,p)=\sum_{j=1}^{\min(r,k)} C_n(r-j,j-1,pj)\qquad(r>0).$$

The claim includes the initial call $a(n)=C_n(n,n,1)$, where $a(n)$ counts the partitions of $n$ into distinct positive parts for which $n$ plus the product of the parts is prime.

## Source or original work

Akash Suresh supplied both recursive programs in the second revision of OEIS A401145. The recurrence states their common counting rule. Sean A. Irvine later extended the table.

## Definitions and assumptions

Here $r$ is the remaining sum, $k$ is the largest allowed next part and $p$ is the accumulated product. The total $n$ stays fixed. An empty sum is zero.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Distinct partitions with a prime sum plus product

https://raw.githubusercontent.com/oeis/oeisdata/de48538e52019dc132e250666b0d677b40045ceb/seq/A401/A401145.seq

Paper 6b2b816f48baa47a9b8b3ca6 / 5 / root

SHA-256: ab3c87c0115cd1198cbbee3139a358dd3899da689f23791ca24e52990890a418

OEIS A401145, revision eleven, lines sixteen through twenty nine. The shared recurrence in the Mathematica and Python programs, including the initial call.

%t A401145 a[n_] := Module[{b},
%t A401145   b[m_, k_, p_] := If[m == 0, Boole[PrimeQ[p + n]],
%t A401145     Sum[b[m - j, j - 1, p*j], {j, 1, Min[m, k]}]];
%t A401145   b[n, n, 1]];
%t A401145 Table[a[n], {n, 1, 170}]
%o A401145 (Python)
%o A401145 from sympy import isprime
%o A401145 def a(n):
%o A401145     def rec(rem, m, pr):
%o A401145         if rem == 0:
%o A401145             return int(isprime(pr + n))
%o A401145         return sum(rec(rem - p, p - 1, pr * p) for p in range(min(rem, m), 0, -1))
%o A401145     return rec(n, n, 1)
%o A401145 print([a(n) for n in range(1, 171)])
