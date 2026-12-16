# Comparing unrestricted partitions with line partitions over larger alphabets

## Original statement

For each fixed integer $q\ge3$, does $q^{-d}\log(f^{(q)}(d)/f^{(q)}_{\{1\}}(d))\to0$?

## Source or original work

Guo, Kuang and Wang ask this in Section 8. Zixuan He answers it in Theorem 1 by proving a common expansion for the unrestricted count and the line count.

## Definitions and assumptions

A coordinate subcube of $[q]^d$ fixes some coordinates and leaves the others free. Its dimension is the number free. Write $f_D^{(q)}(d)$ for partitions allowing dimensions in $D$, omitting the subscript for unrestricted dimensions.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 18, S8 after Problem 8.2

Finally, Corollary 1.6 gives the leading asymptotics for partitions of [q]^{d} under fixed dimension restrictions. For every q\geq 3 , the function r/q^{r} attains its maximum uniquely at r=1 . It remains open to determine the second-order asymptotics and to decide whether f^{(q)}(d)/f^{(q)}_{\{1\}}(d)=\exp(o(q^{d})) , where f^{(q)}(d) counts unrestricted partitions of [q]^{d} .
