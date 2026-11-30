# A library of distinct-oblong square families

The data contain 7,307 distinct symbolic label sets. Every row supplies a square tiled by distinct oblongs for every integer parameter t ≥ 2. The verifier checks the fixtures using standard Python integer arithmetic.

Each JSON record gives the square side Wt+d. An entry (k,x,y,u,v,a,b) gives position (tx+u,ty+v), width tk+a and height tk+b. Distinct base sizes k cannot collide for t≥2 because the short-side adjustment is always −1 or 0. When base sizes agree, their adjustments are checked for inequality. Every reported separating inequality holds at t=2 and has nonnegative slope. The area identity is checked coefficient by coefficient.

These templates arise from binary shifts of coordinate lines of squared-square layouts, including shifts that can be made independently on disconnected collinear segments. The two public source series are the simple perfect and simple imperfect squared-square catalogues. The file and line fields identify the originating tablecode. The short label `double32` denotes a guillotine layout generated from squares with multiplicity at most two in the constructive search. All integer data needed for verification are embedded in each record. [Squared-square catalogues](https://www.squaring.net/downloads/downloads.html)

## Why one parameter suffices

Fix the combinatorial layout with its ordering of horizontal and vertical coordinates, and fix the sign of width minus height in every tile. The cell coordinates then obey a rational linear system. At a fixed outer side length, it has at most one solution.

Indeed, subtract two solutions of the same side. For every tile the width variation equals the height variation. Assign the variation of its y-coordinate to each horizontal boundary segment. Along any internal horizontal interface, both the upper and the lower sides partition the same interval, so their width variations have equal sums by telescoping. Treating the vertical variations as potential differences gives Kirchhoff's law on the graph whose edges are tiles joining their two horizontal boundaries. Every interior node connects to an external horizontal boundary, as can be seen by following a generic vertical line upwards. The top and bottom potentials are zero. Multiplying each node balance by its potential and summing gives a sum of squared edge differences equal to zero. Thus all the height variations vanish. All width variations then vanish, and following a horizontal line inwards from the left boundary fixes all x-coordinates.

Consequently each fixed sign and layout gives either an isolated solution or an affine line of rational coordinate expressions in the outer side. Integral coordinates impose congruences. Positive ordered slab lengths impose interval bounds. Distinct labels remove at most finitely many individual parameters unless two label expressions coincide identically. Since all coordinate ranks are bounded by the number of tiles, finitely many ranked layouts exist at each fixed order. This gives a finite union of isolated label sets and arithmetic affine families, even without any bound on the piece labels.

## Replay

```sh
python3 verify_library.py
```
