# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s two-sided bounds for separated real pair products

## Original statement

    Do there exist constants $0<c_2<c_1$ such that for all sufficiently large positive integers $n$ the following bounds hold?
    
    $$
    \pi(n)+c_2n^{3/4}(\log n)^{-3/2}<F_{\mathbb R}(n)<\pi(n)+c_1n^{3/4}(\log n)^{-3/2}.
    $$

## Source or original work

    Paul Erdős, Problems and results on combinatorial number theory III, 1977, section 9, printed page 67, the real-number question following equation (2).

## Definitions and assumptions

    For a positive integer $n$, let $F_{\mathbb R}(n)$ be the largest size of a finite set $A\subseteq[1,n]$ of real numbers satisfying $|ab-cd|\ge 1$ whenever $a,b,c,d\in A$, $a<b$, $c<d$, and $(a,b)\ne(c,d)$. Write $\pi(n)$ for the number of primes at most $n$, and let $\log$ denote the natural logarithm.

## Source attribution

Authors: Paul Erdős

Location: Paul Erdős, Problems and results on combinatorial number theory III, 1977, section 9, printed page 67, the question asking if equation (1) remains true.

Paul Erdős posed the real-number question. Ralph Alexander constructed examples of linear size, as reported by Paul Erdős in 1980 and by Erdős and Ronald L. Graham. The construction refutes the upper bound in the question.

Previous manuscript commit: `f7cd7cdbb4c90257a1a9a2961035482f3d0224e2`

## 中文题名

埃尔德什关于实数成对乘积分离的双边估计问题

## 中文题面

是否存在常数 $0<c_2<c_1$，使得对所有充分大的正整数 $n$，下列双边估计成立？

$$
\pi(n)+c_2n^{3/4}(\log n)^{-3/2}<F_{\mathbb R}(n)<\pi(n)+c_1n^{3/4}(\log n)^{-3/2}.
$$

## 中文假设

对正整数 $n$，令 $F_{\mathbb R}(n)$ 为实数区间 $[1,n]$ 内满足下述条件的有限集合 $A$ 的最大大小。只要 $a,b,c,d\in A$、$a<b$、$c<d$ 且 $(a,b)\ne(c,d)$，就有 $|ab-cd|\ge 1$。记 $\pi(n)$ 为不超过 $n$ 的素数个数，$\log$ 表示自然对数。

## 中文来源说明

保罗·埃尔德什，《组合数论中的问题与结果 III》，1977 年，第 9 节，印刷第 67 页，式（2）后的实数问题。
