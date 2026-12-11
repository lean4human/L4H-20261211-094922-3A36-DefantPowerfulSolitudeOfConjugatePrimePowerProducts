# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Defant’s question on powerful solitude of products of conjugate prime powers

## Original statement

    Let $\mathcal O_d=\mathcal O_{\mathbb Q(\sqrt d)}$. For every $d\in K$, every prime element $\pi\in\mathcal O_d$, and all positive integers $\alpha_1,\alpha_2,n$, is
    $$x=\pi^{\alpha_1}\overline{\pi}^{\alpha_2}$$
    necessarily $n$-powerfully solitary in $\mathcal O_d$? Here $\overline{\pi}$ denotes quadratic conjugation. In other words, must every $z\in\mathcal O_d\setminus\{0\}$ with $I_n(z)=I_n(x)$ satisfy $|z|=|x|$?

## Source or original work

    Colin Defant, An Extension of the Abundancy Index to Certain Quadratic Rings, arXiv preprint, first version, June 2015. Section Four, page twenty-three, the unnumbered question immediately following the statement of Conjecture Four dot One. The introduction specifies the rings, and Section Two defines the index and solitude.

## Definitions and assumptions

    The radicands are $K=\{-163,-67,-43,-19,-11,-7,-3,-2,-1\}$. Write $\mathcal O_d=\mathbb Z[\omega_d]$ with $\omega_d=(1+\sqrt d)/2$ when $d\equiv 1\pmod 4$ and $\omega_d=\sqrt d$ otherwise. Use the complex embedding in which $\sqrt d$ has positive imaginary part. The absolute value is $|z|=\sqrt{z\overline z}$.
    
    Let $A_d$ consist of the nonzero elements of $\mathcal O_d$ whose arguments lie in $[0,\pi/2)$ for $d=-1$, in $[0,\pi/3)$ for $d=-3$, and in $[0,\pi)$ otherwise. For $n>0$ and $z\ne 0$, set
    $$
    I_n(z)=\frac{\displaystyle\sum_{\substack{u\mid z\\u\in A_d}} |u|^n}{|z|^n}.
    $$
    Divisibility is in $\mathcal O_d$, and the sector chooses exactly one divisor from each associate class.
