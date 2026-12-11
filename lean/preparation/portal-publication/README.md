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

    Mikhail Kurkov posed the equivalent inverse-transform conjecture on December 15, 2021, in the Comments section of OEIS A329369 (Conjecture 2, revision 239, line 10). He gave the forward form on March 10, 2023, in the Formula section of OEIS A284005, an entry created by Antti Karttunen.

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

## Source attribution

Authors: Mikhail Kurkov

Location: OEIS A329369, revision 239, Comments, Conjecture 2, line 10, December 15, 2021. Forward form in OEIS A284005, Formula, archived HTML line 244, March 10, 2023.

Mikhail Kurkov created OEIS A329369 and posed the inverse-transform conjecture there. He later gave the forward form in OEIS A284005. Antti Karttunen created the A284005 entry.

Previous manuscript commit: `1e9c2f2095e21787ebb9ca1bd5d114c393b2238c`

## 中文题面

对每个自然数 \(n\)（含零），下列恒等式是否成立？
\[
a(n)=\sum_{k=0}^{n}\left(\binom{n}{k}\bmod 2\right)b(k).
\]
数列 \(a\) 和 \(b\) 定义如下。各项只对二项式系数取模二的余数，乘积与求和均在自然数中进行。

## 中文来源说明

米哈伊尔·库尔科夫于 2021 年 12 月 15 日在 OEIS A329369 的评论栏提出等价逆变换猜想（猜想 2，第 239 版第 10 行）。他于 2023 年 3 月 10 日在安蒂·卡尔图宁创建的 OEIS A284005 条目的公式栏给出正向表述。
