# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kok’s Conjecture 2.5(b) on linear Jaco graphs with two maximum-degree vertices

## Original statement

    Let $X_n$ be the set of all maximum-degree vertices of the underlying simple undirected graph $J_n(x)$. Write $a(t)=\left\lfloor\frac{t(1+\sqrt{5})^2}{4}\right\rfloor-3$ for OEIS A057843 at its original index $t$. For every integer $n\ge3$, is $\lvert X_n\rvert=2$ equivalent to $n=a(t)$ for some integer $t\ge2$?
    
    The p-graphical clause, read as realization of graph order, asks whether for every integer $t\ge2$ there is an integer $n\ge2$ with $\lvert X_n\rvert=2$ and $n=a(t)$. The realizing family then uses $G_t=J_{a(t)}(x)$ and $p(G_t)=|V(G_t)|=a(t)$.

## Source or original work

    Johan Kok, Integer Sequences with Conjectured Relation with Certain Graph Parameters of the Family of Linear Jaco Graphs, arXiv:2507.16500v1 (22 July 2025), §2.2, Conjecture 2.5(b), printed p. 5, and its shared p-graphical paragraph on p. 6.

## Definitions and assumptions

    For $n\ge3$, Kok starts with the path $v_1v_2v_3$ and $n-3$ isolated vertices. In increasing order $i=3,\ldots,n-1$, add edges from $v_i$ to consecutive later vertices, as many as keep its degree at most $i$. Equivalently set $d_i=|\{j:1\le j<i,\ i\le r_j\}|$ and $r_i=2i-d_i$ in increasing label order. For $1\le i<j\le n$, the undirected edge $v_iv_j$ is present exactly when $j\le r_i$. Table 1 gives $J_2(x)=K_2$ and $X_2=\{v_1,v_2\}$.
    
    OEIS records offset $1,2$. The first terms are $a(1)=-1$, $a(2)=2$, $a(3)=4$ and $a(4)=7$. The principal equivalence starts at $n=3$. The shared paragraph writes $p(G)=|X|=2$ for part (b). Taking $|X|=2$ as the condition that selects the graphs, we use the order of each selected graph as the numerical parameter in the definition from §1. The shared paragraph permits $J_2(x)$, which realizes $t=2$. Within $n\ge3$, the realizing indices start at $t=3$.
