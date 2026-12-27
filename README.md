# Maximum number of connected sets in graphs with exactly four cycles

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. Correspondence to Xiaojuan Luo.

[Paper](four-cycles.pdf) · [LaTeX](four-cycles.tex) · [Lean theorem](source/formal/FourCycles42.lean) · [Reproduction guide](source/README.md)

We treat the maximum in the first part of [Section 5.3(1)](https://arxiv.org/pdf/2612.02504v1#page=17) at four actual simple cycles. Count every nonempty vertex subset inducing a connected graph, including singletons and the entire graph. Cycles may have chords. A connected simple graph with four cycles exists exactly for n ≥ 6. The maximum is 2^(n−1) + n + 3. The following list is up to graph isomorphism. Pieces share just their root.

* From six vertices on, take a diamond rooted at a degree-three vertex, a triangle and n−6 pendant edges.
* At seven vertices, a second graph consists of a copy of K₂,₃ rooted at a degree-three vertex and a triangle.
* From nine vertices on, a second graph consists of four triangles and n−9 pendant edges.

Dossou-Olory, Alghafri and Gnonlonfoun proved the cactus result and the three-cycle bound. The paper compares the other class directly, including small orders, and explains how the three-cycle bound also applies after a reduction for n ≥ 8. We make no priority claim.

The archive S.zip is a copy of source/. The formal proof is independent of the finite enumeration. To compile the paper run pdflatex twice on four-cycles.tex. The Apache-2.0 license covers original code. The authors retain rights in the article and permit its distribution with this project. Third-party dependencies are separate.

Bowen Zuo provided the ideas, decisions and methods. AI assisted with work including writing code. Xiaojuan Luo oversaw the research direction.
