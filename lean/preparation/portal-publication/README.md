# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling–Moses Table 5 maximum for the unit-coefficient complementary equation

## Original statement

    For every integer $k\ge 1$, does every solution $(a,b)$ in the assumptions below satisfy
    $$\max_{n\ge 0}(a_n-3n)=a_0=k+2\,?$$
    That is, is $a_n-3n\le k+2$ at every index $n\ge 0$, with equality at $n=0$?

## Source or original work

    Clark Kimberling and Peter J. C. Moses, Complementary Equations with Advanced Subscripts, Journal of Integer Sequences 24 (2021), Article 21.3.3. §6, printed p. 15, equation (17) and the displayed maximum, Table 5 on p. 16, and the paragraph after Conjecture 20 on p. 17. The authors state the maximum as an extrapolation from Table 5 and experiments. Section 1, p. 2, defines complementarity.

## Definitions and assumptions

    The sequences $(a_n)_{n\ge 0}$ and $(b_n)_{n\ge 0}$ are strictly increasing and take positive integer values. Their ranges partition the positive integers. Take $(u,v,c)=(1,1,0)$ in equation (17), so $b_0=1$ and
    $$a_n=b_n+b_{n+k}\qquad (n=0,1,2,\ldots).$$
    The recurrence holds at index zero, and the deviation $a_n-3n$ is computed in the integers.
