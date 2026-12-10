# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kurkov’s parity-weighted binomial transform conjecture for OEIS A284005

## Original statement

    Does the following identity hold for every natural number \(n\), including zero?
    \[
    a(n)=\sum_{k=0}^{n}\left(\binom{n}{k}\bmod 2\right)b(k).
    \]
    Here \(a\) and \(b\) are defined below. Reduce each binomial coefficient modulo two, then take the products and the sum in the natural numbers.

## Source or original work

    Mikhail Kurkov posed this conjecture on March 10, 2023, in the Formula section of OEIS A284005, an entry created by Antti Karttunen. The formula links to OEIS A329369 for the sequence that counts permutations.

## Definitions and assumptions

    Let \(w_2(r)\) be the number of ones in the binary expansion of \(r\), with \(w_2(0)=0\). Define \(a=\mathrm{A284005}\) by \(a(0)=1\), \(a(1)=2\), and
    \[
    a(r)=(1+w_2(r))\,a\!\left(\left\lfloor r/2\right\rfloor\right)
    \qquad(r>1).
    \]
    
    For \(k\ge 0\), let \(w\) be its binary digit length, taking \(w=1\) when \(k=0\). Write \(k=\sum_{i=0}^{w-1}d_i2^i\), with \(d_i\in\{0,1\}\), and put \(m=w+1\). Define \(b(k)=\mathrm{A329369}(k)\) to be the number of permutations \(\pi\) of \(\{1,\ldots,m\}\) with excedance set
    \[
    \{\,j:\pi(j)>j\,\}=\{\,m-i:1\le i<m,\ d_{i-1}=1\,\}.
    \]
    Adding a leading zero adds a first position that must be fixed, so the count is independent of leading-zero padding.
