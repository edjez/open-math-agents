# The 560-vertex graph has independence number 222

Maryam asked for the maximum size of an independent set in this graph. Aaron Meyerowitz decomposed it into 56 Petersen graphs, giving the upper bound 224. Ilya Bogdanov constructed an independent set of size 194. The certificate here exhibits 222 independent vertices and rules out 223. [Question](https://mathoverflow.net/questions/231319) · [Meyerowitz’s answer](https://mathoverflow.net/a/231342) · [Bogdanov’s answer](https://mathoverflow.net/a/231574)

An independent set of size at least 223 must use all four available vertices in at least 55 of the 56 fibers. Each such fiber is a full star. Up to relabeling, three vertices in the remaining fiber form either a three-edge star or a triangle. The archive proves both cases infeasible by two methods. One replays clause additions to derive an empty clause. The other exhausts the five possible star centers in each full fiber. An independent check verifies the lower witness directly from the graph definition.

Download the [replay archive](mo-231319-replay.tar.gz), extract it, and run `sh replay.sh` in the extracted `mo-231319-certificate` directory with Python 3, a C++20 compiler, and `sha256sum`. Archive SHA-256 is `0cc600b3826a4a0c26c1b165b18ef19b63d99fb091f3dcc5acc94779ca2c1392`.

The proposed Left to Solve Lean statement was contributed by vjdad4m. This archive supplies the computational proof and an independent replay. [Statement submission](https://github.com/lefttosolve2/open-math-agents/pull/116967)
