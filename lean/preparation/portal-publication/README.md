# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting completions of a distinct partition with a prime sum plus product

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
