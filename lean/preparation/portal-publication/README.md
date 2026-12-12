# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Small kernels of prescribed radius in strongly connected bipartite digraphs

## Original statement

    For every integer $q \ge 3$, is there a nonnegative integer $C_q$ depending only on $q$ such that every finite strongly connected bipartite digraph $D$ has a $q$-kernel $Q$ with the following size bound?
    
    $$
    |Q| \le \frac{|V(D)|}{q+1} + C_q.
    $$

## Source or original work

    Irena Penev, Maya Stein and Ana Trujillo-Negrete. Small kernels of prescribed radius in digraphs. First arXiv version, August 2026. Introduction, page two, the paragraph after the remark on Question One dot Five asking about the bipartite case of Question One dot Four. The abstract records the even-radius case as open.

## Definitions and assumptions

    A digraph has no loops and at most one arc per ordered pair of vertices. Opposite arcs may coexist. Strong connectivity means that each ordered pair of vertices is joined by a directed path from the first vertex to the second. Bipartiteness refers to the underlying undirected graph.
    
    A $q$-kernel of $D$ is a vertex set $Q \subseteq V(D)$ with no arc between its members such that each vertex can be reached from some member of $Q$ along a directed path of length at most $q$. Path length counts arcs and may be zero.
