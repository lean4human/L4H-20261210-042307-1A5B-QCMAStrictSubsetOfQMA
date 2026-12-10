# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strict containment of Quantum Classical Merlin–Arthur in Quantum Merlin–Arthur for promise problems

## Original statement

    Is $\mathrm{QCMA}\subsetneq\mathrm{QMA}$ as classes of binary promise problems? A promise problem is a pair $(Y,N)$ of subsets of $\{0,1\}^*$ with $Y\cap N=\varnothing$. Its promised yes- and no-instances are the elements of $Y$ and $N$, respectively.
    
    Membership in either class requires a polynomially bounded witness length $m:\mathbb N\to\mathbb N$ and a deterministic classical polynomial-time Turing machine that generates a quantum verifier circuit $V_x$ on every binary input $x$. The circuit takes its witness on the first $m(|x|)$ wires and prepares its remaining wires in the zero state. After applying its gates, the circuit measures a designated wire in the computational basis and accepts on outcome $1$. Write $p_x(w)$ for its acceptance probability on witness $w$.
    
    For $\mathrm{QCMA}$ (Quantum Classical Merlin–Arthur), the admissible witnesses are $m(|x|)$-bit strings supplied as computational basis states. For $\mathrm{QMA}$ (Quantum Merlin–Arthur), they are arbitrary normalized pure states on $m(|x|)$ qubits. In each class, the verifier must satisfy
    $$
    \begin{aligned}
    &\forall x\in Y,\quad \exists w \quad p_x(w)\ge \tfrac23,\\
    &\forall x\in N,\quad \forall w \quad p_x(w)\le \tfrac13.
    \end{aligned}
    $$
    The witness quantifiers range over the admissible witnesses for the class in question. The acceptance bounds apply only on $Y\cup N$. Strict containment means that every QCMA promise problem is in QMA and that some promise problem $(Y,N)$ belongs to QMA and has no QCMA verifier.

## Source or original work

    Kiera Hutton, Arthur Mehta, and Andrej Vukovic, Deciding Whether a C–Q Channel Preserves a Bit is QCMA-Complete, arXiv:2508.10664v1 (14 August 2025). §1, p. 2 restates the conjectural strictness of the first containment. In §2, p. 3 defines promise problems and p. 4 describes QMA and gives the QCMA verifier in Definition 2.1. Dorit Aharonov and Tomer Naveh, Quantum NP — A Survey, arXiv:quant-ph/0210077 (2002), introduced QCMA. Scott Aaronson and Greg Kuperberg, Quantum Versus Classical Proofs and Advice, arXiv:quant-ph/0604056 (2006), Theory of Computing (2007), discuss whether the classes are equal in the Introduction.

## Definitions and assumptions

    The classical generator has no oracle. The circuits use the fixed finite universal gate set $H,T,X,\mathrm{CNOT},\mathrm{Toffoli}$, and their width and gate count are polynomially bounded in the input length. One prover supplies a single witness register. For each fixed circuit the acceptance probability is affine in the witness density matrix, so either pure or mixed quantum witnesses give the same QMA completeness and soundness conditions.
