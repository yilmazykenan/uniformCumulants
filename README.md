# Cumulants of the centered uniform distribution in Lean 4

**Y. Kenan Yılmaz** · [ORCID 0009-0003-0368-556X](https://orcid.org/0009-0003-0368-556X) · Version 1.1.0

[Paper (PDF)](uniformCumulants.pdf) · [LaTeX source](uniformCumulants.tex)

The paper dated 21 December 2026 documents the original Lean 4.24.0 verification. For version 1.1.0, use the Lean 4.37.1 build instructions below.

The variance of the uniform law on an interval of length one is $1/12$. What takes its place at higher orders? The next three even cumulants are $-1/120$, $1/252$ and $-1/240$. In Lean we derive the whole sequence from the log moment generating function of the uniform law.

Let $U(u)=u$ under Lebesgue measure restricted to $(-1/2,1/2]$. Put $M(t)=\mathbb E[e^{tU}]$, $K(t)=\log M(t)$ and $\kappa_n=K^{(n)}(0)$ for $n\ge1$. The formal results are

$$
\kappa_{2m+1}=0\quad(m\ge0),\qquad
\kappa_{2m}=\frac{B_{2m}}{2m}
=(-1)^{m+1}\frac{(2m)!}{m(2\pi)^{2m}}\sum_{j=1}^{\infty} j^{-2m}\quad(m\ge1).
$$

The series is strictly positive. Thus division by an even-order cumulant is valid at every positive even order. In particular, if $k$ is odd, $\kappa_{k+1}$ can serve as a denominator without a further nonvanishing assumption.

## How the proof works

For $t\ne0$, integrate the exponential over the interval. Differentiate its logarithm, then multiply by $t$. This produces

$$
tK'(t)=\frac{t}{e^t-1}+\frac{t}{2}-1.
$$

At zero the left side vanishes. The constant and linear terms cancel on the right when the quotient is expanded using $B_1=-1/2$. The proof bounds the absolute values of the even terms by $2\zeta(2)(|t|/(2\pi))^{2m}$ for $m\ge1$. On $|t|<2\pi$ this justifies the Cauchy product with the exponential series. Uniqueness of analytic coefficients identifies $\kappa_n/(n-1)!$ at every positive degree. Mathlib's `hasSum_zeta_nat` supplies Euler's identity.

This argument connects probability, power series and number theory through the same variable. In particular, it checks the analytic step needed to pass from a formal Bernoulli identity to derivatives of an integral.

## What to inspect

[Challenge.lean](Challenge.lean) gives four concrete definitions and ten theorem statements. [Solution.lean](Solution.lean) supplies the proofs under the same names. The files are built separately. Only the challenge has deliberate proof placeholders. For use in another Lean file, write `import UniformCumulants`. Each declaration below has the prefix `UniformCumulants.`.

| Declaration | Statement |
| --- | --- |
| `uniform_probability` | Restricted Lebesgue measure has mass one. |
| `analytic_K` | $K$ is real analytic at every real argument. |
| `uniform_mgf` | $M(t)=e^{-t/2}(e^t-1)/t$ for $t\ne0$. |
| `scaled_deriv_cgf` | $tK'(t)=(t/2)(e^t+1)/(e^t-1)-1$ for $t\ne0$. |
| `deriv_cgf` | $K'(t)=1/(e^t-1)-1/t+1/2$ for $t\ne0$. |
| `cumulant_even` | $\kappa_{2m}=B_{2m}/(2m)$ for $m\ge1$. |
| `cumulant_odd` | $\kappa_{2m+1}=0$ for $m\ge0$, including the mean. |
| `cumulant_even_ne_zero` | $\kappa_{2m}\ne0$ for $m\ge1$. |
| `cumulant_succ_ne_zero` | $\kappa_{k+1}\ne0$ for odd natural $k$. |
| `cumulant_even_zeta` | The signed inverse-power formula above holds for $m\ge1$. |

## Reproduce the checks

Use Git and [Elan](https://lean-lang.org/install/) on Linux. Lean and Mathlib are pinned to 4.37.1. Run these commands from the project root.

```sh
lake exe cache get $(awk '/^public import / {print $3}' Solution.lean)
lake build
lake env lean -DwarningAsError=true Solution.lean
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) prints the ten types and axiom dependencies. Compare the output with [the recorded audit](audit.txt). Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`. For an independent comparison, run `lake comparator` on a clean checkout with bubblewrap available. The [configuration](comparator.json) lists every theorem in the table.

## Sources and credit

These formulas are classical. [Amdeberhan, Moll and Vignat](https://arxiv.org/abs/1202.1203) treat the uniform law on $[-1,1]$ in [Section 7, equations (7.21)–(7.25)](https://www.math.tulane.edu/~vhm/papers_html/narayana.pdf#page=20). Dividing that variable by two scales cumulants of order $n$ by $2^{-n}$. This development proves the unit case directly. It does not formalize the paper's polynomial results. See also [DLMF §24.2](https://dlmf.nist.gov/24.2) and [DLMF §25.6](https://dlmf.nist.gov/25.6).

The original ten results were checked on Lean 4.24.0. This version updates Mathlib calls and separates the statements from the proofs. The author directed the project and received substantial assistance from OpenAI ChatGPT and Codex in preparing the note and developing the formalization. See [formalization.yaml](formalization.yaml) for sources, automation, and review status. No independent peer review is claimed.

The Lean project is distributed under [Apache 2.0](LICENSE). This license excludes the accompanying paper and its LaTeX source. References and dependencies retain their respective licenses.
