# Proof of the Y₆₄ non-uniqueness result

The [main statement](../Y64/Conclusion.lean) has two explicit witnesses on $\mathrm{Fin}(1024)$ with labels $0,1,2,3$. We use $W=\mathbf F_2^5$ with the usual dot product. Its elements are written as integers from 0 through 31 with low bit first. Addition on $W$ is XOR, denoted `⊞` in Lean. A point $(t,u)$ has number $32t+u$.

## 1. The two colorings

For each witness there is one table $G_t:W\to\mathbf F_2$ for each $t\in W$. [Data.lean](../Y64/Data.lean) lists them in two integers. Bit $32t+x$ of the relevant integer is $G_t(x)$. Define a word by

$$
w_{t,u}(c,x)=G_t(x)+u\cdot x+c(t\cdot x),\qquad c\in\mathbf F_2,\quad x\in W.
$$

The two positions with $x=0$ always contain zeros. Their removal preserves Hamming distances. Label 0 means equality. Within one fibre $t$ the other pairs get label 3. Across fibres label 1 means distance 36 and label 2 means distance 28. The following facts cover every row of both tables.

* `Certificate.validA` and `Certificate.validB` check $G_t(0)=0$ and the two possible cross distances for every $t\ne s$ and $w=u+v$.
* `weight_sum` identifies the low 32-bit population count with a sum of indicators. `hamming_eq` identifies the optimized distance with the cardinality of the set of differing word positions.
* `K_same` gives distance 32 within a fibre for distinct points. `word_injective` establishes distinctness of the 1,024 words. `Origin.distance_rule` proves the exact equivalence between label and distance on the retained positions.

### Where the truth tables come from

For a separate construction check, represent field elements by polynomials modulo $X^5+X^2+1$. Let $E_2(z)$ be the second elementary symmetric function of $z,z^2,z^4,z^8,z^{16}$. For field parameter $r$ and bit $b$, put

$$
Q_r(y,b)=E_2(ry)+b\operatorname{Tr}(ry).
$$

The integer encoding of $(y,b)$ is $y+32b$. Use the marked coordinate $m=32$ in the first construction and $m=1$ in the second. Use complement $e(x)=x$ for $m=32$ and $e(x)=2x$ for $m=1$, where $2x$ is an integer shift. The original position is $e(x)\mathbin{\mathrm{xor}}(cm)$. The fibre index is determined by

$$
t\cdot x = Q_r(e(x))+Q_r(e(x)\mathbin{\mathrm{xor}}m)+Q_r(m).
$$

The resulting word in these positions is $Q_r(e(x)\mathbin{\mathrm{xor}}(cm))+cQ_r(m)+u\cdot x$. [Origin.lean](../Y64/Origin.lean) checks both coordinate permutations, the mutually inverse parameter tables, the polar identity, and equality with the packed words for every input. It uses explicit five-bit polynomial operations, including all ten conjugate products. The main non-uniqueness theorem uses only the literal truth tables and their verified properties.

## 2. Row sums and the square of the signed matrix

Let $\chi_u(x)=(-1)^{u\cdot x}$ and $b_t(x)=(-1)^{G_t(x)}$. Write $K_{pq}=64-2d(p,q)$ using the 64 positions. Its four label values are $64,-8,8,0$, respectively. For fixed $p=(t,u)$ and target fibre $k$,

$$
K_{p,(k,w)}=\sum_{x\in W} A_{p,k}(x)\chi_w(x),\qquad
A_{p,k}(x)=(1+\chi_t(x)\chi_k(x))b_t(x)b_k(x)\chi_u(x).
$$

By character orthogonality the sum over $w$ is $32A_{p,k}(0)=64$. Summing over a second row $q=(s,v)$ uses the bilinear Parseval identity

$$
\sum_w K_{p,(k,w)}K_{q,(k,w)}
=32\sum_x A_{p,k}(x)A_{q,k}(x).
$$

In the sum over $k$, the two factors $b_k(x)$ cancel. The remaining two character factors satisfy

$$
\sum_k (1+\chi_t(x)\chi_k(x))(1+\chi_s(x)\chi_k(x))
=32(1+\chi_t(x)\chi_s(x))+64[x=0].
$$

The term at zero has all other signs equal to 1. Thus `K_square` in [Harmonic.lean](../Y64/Harmonic.lean) gives $K^2=1024K+2048J$, where $J$ is the all-ones matrix.

## 3. Recovering every intersection number

Let $E$ be the identity matrix and $D$ indicate equal fibres. In addition to the identity rule, the symmetric products are

$$
D^2=32D,\quad DJ=32J,\quad J^2=1024J,\quad
DK=64J,\quad JK=2048J,\quad K^2=1024K+2048J.
$$

For the label matrices $A_i$ we have

$$
\begin{aligned}
16A_0 &= 16E,\\
16A_1 &= 64E-8D+8J-K,\\
16A_2 &= -64E-8D+8J+K,\\
16A_3 &= -16E+16D .
\end{aligned}
$$

[Intersections.lean](../Y64/Intersections.lean) proves the action of a general linear combination on a column. The theorem `Form.product` computes the product at each ordered pair. The finite identity `product_values` checks that on label $h$ the resulting number is $256p_{ij}^h$, for all $i,j,h$, including 0. The summand in that product is 256 exactly when $c(p,z)=i$ and $c(z,q)=j$. It is zero otherwise. Hence cancelling 256 gives the required cardinality, with no excluded endpoints.

All labels occur since $p_{ii}^0$ is positive for each $i$. The label function itself gives a partition, and symmetry and the diagonal property follow from its definition. The [parameter check](../Y64/Parameters.lean) compares the numerical table to 16 times the expressions in [the published authors' preprint, p. 10](https://arxiv.org/pdf/0802.1425#page=10). The choice of rows and columns is $B_i[j,h]=p_{ij}^h$.

## 4. What a vertex bijection must preserve

Any label-preserving bijection must preserve the partition into fibres because labels 0 and 3 determine it. It also preserves $K$. Fix two fibres $t\ne s$. In the block from $t$ to $s$, row $u$ agrees with row $u+t+s$ by the Fourier formula. Conversely, `row_inner` in [Matching.lean](../Y64/Matching.lean) gives

$$
\sum_w K_{(t,u),(s,w)} K_{(t,v),(s,w)}
=2048\bigl([u=v]+[t+s=u+v]\bigr).
$$

Comparing with the squared norm shows that $u+t+s$ is the unique different copy. This conclusion uses only equality of rows on the target fibre.

Write a putative isomorphism from the second witness to the first as $(t,u)\mapsto(\sigma(t),\psi_t(u))$. Transporting the row copies gives

$$
\psi_t(u+t+s)=\psi_t(u)+\sigma(t)+\sigma(s).
$$

The identity holds for $t=s$ as well. Put $L(d)=\sigma(0)+\sigma(d)$. The case $t=0$ gives $\psi_0(u+d)=\psi_0(u)+L(d)$. Applying this equation twice proves additivity of $L$. Now $\sigma(t)+\sigma(s)=L(t+s)$ and $\psi_t(u+a)=\psi_t(u)+L(a)$ for every fibre. In particular all three differences appearing below transform in the same way.

## 5. Two rectangles suffice

In the first witness let $f_{ts}(w)$ indicate label 1, with $w=u+v$. The finite certificate `predicted_distance` and the bit identity `neg_formula` show that, whenever $t\ne s$,

$$
f_{ts}(w) = q_{t+s}(w)+\ell_{ts}\cdot w + c_{ts}.
$$

Each $q_d$ is a sum of four products of linear forms, read from the strict upper triangle of a binary matrix. Its second difference

$$
f_{ts}(w)+f_{ts}(w+a)+f_{ts}(w+b)+f_{ts}(w+a+b)
$$

depends only on $t+s,a,b$. For a product of linear forms $L_1L_2$ the contribution is $L_1(a)L_2(b)+L_1(b)L_2(a)$. The affine terms contribute zero. This is proved symbolically in [Rectangle.lean](../Y64/Rectangle.lean).

The four summands count modulo 2 the label-1 edges between rows $(t,u),(t,u+a)$ and columns $(s,v),(s,v+b)$. Take $u=v=0$, $a=2$, $b=16$ in the second witness. With row and column numbers in the canonical numbering, the labels are

| Fibre pair | Rows | Columns | $2\times2$ block by rows | Parity |
|---|---|---|---|---:|
| $(0,1)$ | 0, 2 | 32, 48 | $(2,2)$ and $(2,2)$ | 0 |
| $(2,3)$ | 64, 66 | 96, 112 | $(2,2)$ and $(2,1)$ | 1 |

Both triples of differences are $(1,2,16)$. Their images in the first witness would both have triple $(L(1),L(2),L(16))$. This forces equal parities, contradicting the verified entries. Taking the inverse handles the other orientation. The theorem `nonunique` transfers both schemes to `Fin 1024` by an explicit bijection. Since the four valencies are pairwise distinct, `no_relabeling` also rules out an isomorphism with a permutation of the labels.

These eight concrete entries can be checked directly after the build.

```lean
import Y64
open Y64

example : numbered second 0 32 = 2 ∧ numbered second 0 48 = 2 ∧
    numbered second 2 32 = 2 ∧ numbered second 2 48 = 2 := by
  decide +kernel

example : numbered second 64 96 = 2 ∧ numbered second 64 112 = 2 ∧
    numbered second 66 96 = 2 ∧ numbered second 66 112 = 1 := by
  decide +kernel
```

The proof addresses only the non-uniqueness of this particular intersection table. It leaves open the total number of realizations.
