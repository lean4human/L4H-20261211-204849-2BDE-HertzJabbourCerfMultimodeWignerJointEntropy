# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hertz–Jabbour–Cerf conjecture on multimode Wigner joint entropy

## Original statement

    Prove or disprove the following conjecture. For every positive integer $n$, every $\hbar>0$, and every $n$-mode quantum state $\rho$ whose Wigner function $W_\rho$ is nonnegative at every point of phase space,
    $$
    h(W_\rho)=-\int_{\mathbb R^{2n}} W_\rho(x,p)\ln W_\rho(x,p)\,d x\,d p
    \ \ge\ n\ln(\pi e\hbar).
    $$
    Here $x,p\in\mathbb R^n$ are the position and momentum coordinates. The entropy is taken over all the coordinates jointly, with $0\ln 0=0$.

## Source or original work

    Anaelle Hertz, Michael G. Jabbour and Nicolas J. Cerf, Entropy-power uncertainty relations: towards a tight inequality for all Gaussian pure states, 2017. Section Three, subsection D, page eight, equation fifty-four.

## Definitions and assumptions

    A state $\rho$ is a positive trace-class operator of trace one on $L^2(\mathbb R^n;\mathbb C)$. It can be expressed as a countable mixture of unit wavefunctions $\psi_j$ with weights $a_j\ge 0$ and $\sum_j a_j=1$. With the normalization of the paper, its Wigner function is
    $$
    W_\rho(x,p)
    =\frac{1}{(2\pi\hbar)^n}\sum_j a_j
     \int_{\mathbb R^n} e^{-\mathrm i\,p\cdot y/\hbar}
     \psi_j(x+y/2)\,\overline{\psi_j(x-y/2)}\,d y.
    $$
    A nonnegative $W_\rho$ integrates to one. By Cauchy–Schwarz it is bounded above by $B=(\pi\hbar)^{-n}$. The entropy therefore has a well-defined extended value, including $+\infty$. The Lean target uses the equivalent inequality
    $$
    \int_{\mathbb R^{2n}} W_\rho(x,p)\ln\!\left(\frac{B}{W_\rho(x,p)}\right)\,d x\,d p\ \ge\ n,
    $$
    with the integrand set to zero where $W_\rho=0$. This follows by subtracting $n\ln(\pi\hbar)$ from both sides of the conjectured inequality.
