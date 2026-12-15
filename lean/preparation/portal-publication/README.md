# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    NP-completeness of signed-state realization on path blow-ups with variable fibre size

## Original statement

    Let $r\ge 4$ and $q\ge 2$ vary with the input. The graph $P_r[q]$ consists of $r$ ordered independent fibres of $q$ vertices each, with all edges between consecutive fibres and no other edges. Given an explicit signed state on $P_r[q]$, decide whether it has an induced realization in a finite abelian Cayley graph on exactly $(r+1)q$ vertices. Prove that this decision problem is NP-complete under polynomial-time many-one reductions.

## Source or original work

    Rigobert Fokam Souop and Laurent Bitjoka, Rigidity and complexity of signed states in minimum abelian Cayley hosts, arXiv:2612.18350v1 (2026). Section 6, third question, variable fibre size clause, page 18.

## Definitions and assumptions

    Orient all edges from the earlier fibre to the later fibre. A signed state partitions all edges into nonempty classes, gives each oriented edge $e$ a sign $\sigma_e\in\{1,-1\}$, and marks the classes declared to be involutions. For $e=(u,v)$ in class $c(e)$, the labelling must satisfy $f(v)-f(u)=\sigma_e g_{c(e)}$. A marked class $c$ requires $2g_c=0$. Distinct classes may use the same gain up to sign.
    
    The host has a finite abelian group $A$, a symmetric connection set $S\subseteq A\setminus\{0\}$, and an injective labelling $f$ of the input vertices. For distinct vertices $u,v$, adjacency is equivalent to $f(v)-f(u)\in S$.
    
    The binary input encodes $r$, $q$, and the length of the full edge table, then all signed class codes in fibre, tail, head order and one involution bit per class. Bit strings that fail to encode a valid instance are rejected.
