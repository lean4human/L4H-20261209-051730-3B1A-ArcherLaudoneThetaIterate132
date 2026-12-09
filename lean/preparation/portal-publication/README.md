# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Archer–Laudone Conjecture 4.5 on 132 avoidance through the second iterate of the fundamental bijection

## Original statement

    For a permutation $\pi$ of $[n]=\{1,\ldots,n\}$, write each cycle with its largest entry first, order the cycles by increasing largest entry, and erase the parentheses. Read the resulting word as the one-line permutation $\theta(\pi)$. Let $t_n^2(132)$ count the permutations for which $\pi$, $\theta(\pi)$, and $\theta^2(\pi)$ all avoid the classical pattern $132$.
    
    Prove that for every integer $n\ge 2$, with $m=\lfloor n/3\rfloor$, the following formula holds.
    
    $$
    t_n^2(132)=
    \begin{cases}
    m^3+3m^2+2m-1 & n=3m,\\
    m^3+4m^2+4m & n=3m+1,\\
    m^3+5m^2+7m+2 & n=3m+2.
    \end{cases}
    $$

## Source or original work

    Kassie Archer and Robert P. Laudone, Pattern avoidance and the fundamental bijection, arXiv:2407.06338v1 (8 July 2024), §4, Conjecture 4.5, p. 15, the displayed formula for the second iterate. The cycle convention is in §2, p. 2, and the iterated avoidance count is defined at the start of §4, p. 11.

## Definitions and assumptions

    A permutation $w$ avoids $132$ if there are no positions $i<j<k$ with $w_i<w_k<w_j$. The positions need only be strictly increasing. Here $\theta^2(\pi)=\theta(\theta(\pi))$.
