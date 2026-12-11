# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Characterization of Gaussian binomial quotients with exceptional coefficients

## Original statement

    Characterize all quadruples $(N,k,a,b)$ for which
    $$P(q)=\frac{\genfrac{[}{]}{0pt}{}{N}{k}_q}{[a]_q[b]_q}$$
    is a polynomial with coefficients equal to $-1$ at degrees $1$ and $D-1$, where $D=\deg P$, and nonnegative coefficients at every other degree. The two specified indices can coincide when $D=2$.
    
    Establish the following arithmetic characterization. Put $L=k(N-k)-(a-1)-(b-1)$. Let $C(t)$ count the nonnegative integer tuples $(u,v,x_1,\ldots,x_k)$ such that
    $$a u+b v+\sum_{j=1}^k jx_j=t.$$
    Set $C(t)=0$ for $t<0$. For a positive integer $h$, put $(\Delta_h f)(t)=f(t)-f(t-h)$, using zero for negative indices, and set
    $$A=\Delta_1^2\left(\prod_{j=1}^k\Delta_{N-k+j}\right) C,$$
    where the product means composition. The required quadruples are exactly those satisfying all three conditions.
    
    1. $0<k<N$, $a,b\ge 2$, and $L\ge 2$.
    2. For every integer $d$ with $2\le d\le\max(a,b)$,
       $$\left\lfloor\frac{k}{d}\right\rfloor+\left\lfloor\frac{N-k}{d}\right\rfloor+\mathbf{1}_{d\mid a}+\mathbf{1}_{d\mid b}\le\left\lfloor\frac{N}{d}\right\rfloor.$$
    3. For every integer $t$ with $2\le t\le\lfloor L/2\rfloor$, one has $A(t)\ge 0$.
    
    Here each divisibility indicator is one when the divisibility holds and zero otherwise.

## Source or original work

    Madjid Mirzavaziri and Daniel Yaqubi, Graph binomial coefficients and a positivity conjecture of Guo and Krattenthaler, first arXiv version, October 13, 2026. Section Seven, first sentence of Problem Seven dot Two, printed page sixteen.

## Definitions and assumptions

    Let $N,k,a,b$ be integers with $0\le k\le N$ and $a,b\ge 1$. For a positive integer $n$, the $q$-integer is $[n]_q=\sum_{j=0}^{n-1}q^j$. The Gaussian binomial coefficient is
    $$\genfrac{[}{]}{0pt}{}{N}{k}_q=\prod_{j=1}^{k}\frac{1-q^{N-k+j}}{1-q^j},$$
    with empty product one. Polynomiality means that $P\in\mathbb Z[q]$ satisfies the exact identity $\genfrac{[}{]}{0pt}{}{N}{k}_q=[a]_q[b]_qP(q)$.
