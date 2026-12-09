# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Muller–Saniga–Giorgetti–de Boutray–Holweck conjecture on odd negative-line counts in linear doilies

## Original statement

    For each integer $N\ge 2$, let $V=(\mathbb{F}_2^2)^N$ with the symplectic pairing
    $$
    B(u,v)=\sum_{j=1}^{N}(x_jt_j+z_jy_j),\qquad u_j=(x_j,z_j),\quad v_j=(y_j,t_j).
    $$
    A linear $N$-qubit doily is the geometry of a four-dimensional subspace $U\le V$ on which $B$ is nondegenerate. The points are the nonzero vectors of $U$. The lines are the unordered triples $\{u,v,u+v\}$ for distinct nonzero $u,v\in U$ with $B(u,v)=0$.
    
    Label each point $w$ by the tensor product $P(w)$ of its single-qubit Pauli matrices, using $(0,0)\mapsto I$, $(1,0)\mapsto X$, $(0,1)\mapsto Z$ and $(1,1)\mapsto Y=\mathrm{i}XZ$, with the canonical unsigned representatives. A line is negative if the ordinary matrix product $P(u)P(v)P(u+v)$ is $-I_{2^N}$. The three matrices commute.
    
    Prove that for every $N\ge 2$ every linear $N$-qubit doily has an odd number of negative lines.

## Source or original work

    Axel Muller, Metod Saniga, Alain Giorgetti, Henri de Boutray and Frédéric Holweck. Multi-qubit doilies: Enumeration for all ranks and classification for ranks four and five. arXiv:2206.03599v2 (25 November 2022). Journal of Computational Science 64 (2022), 101853. DOI 10.1016/j.jocs.2022.101853. §5.4, “Specific behavior of linear doilies”, printed and PDF p. 18, Property (a) and the conjecture extending it to every N ≥ 2. The definition of a linear doily is in §2.2 (p. 5). The pairing, Pauli labels and negative-line convention are in §1, Eqs. (1)–(3) (pp. 2–3).

## Definitions and assumptions

    The radical of $B|_U$ is zero. The pairing and subspace are over $\mathbb{F}_2$, and the Pauli products are over $\mathbb{C}$. Swapping the two coordinates at each qubit converts the encoding in Eq. (3) of the paper to the encoding above and preserves the pairing and observables.
