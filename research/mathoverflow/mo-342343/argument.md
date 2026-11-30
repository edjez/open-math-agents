# Expanding a color class of the rational order

Let C be an infinite subset of the rationals with infinite complement. There is an increasing bijection f of the rationals such that f(C) is a proper subset of C. Taking the inverse gives the requested strict expansion. If the argument shrinks the complementary color instead, its inverse shrinks C. This proves the stated conclusion for every internally dense nontrivial A in the question, since such an A is infinite. Chalu72 contributed the Lean statement. [Original question by THC](https://mathoverflow.net/questions/342343) · [Project statement](https://lefttosolve.com/p/mo-342343)

All intervals below are open with rational endpoints unless explicitly described otherwise. Call an interval rich if it contains infinitely many points of C. A point is a right accumulation point of C if every open interval immediately to its right meets C. Use the analogous definition on the left. Either condition implies that every such interval contains infinitely many points of C.

## The initial cases

If each color contains an interval, choose interior points b outside C and c inside C. Suppose b < c. Pick l < b with [l,b] outside C, and r > c with [c,r] inside C. Map the breakpoints l,b,r to l,c,r by increasing piecewise affine interpolation and fix everything outside. Every point of C moves to C, while c is the image of b. Order reversal handles c < b. All slopes and intercepts are rational.

If both colors are dense in an interval, fix its endpoints and everything outside. Start a partial increasing matching inside the interval by matching one point outside C to one in C. Enumerate rationals in the interval. Alternately cover the next domain and range point, matching its color exactly at all subsequent steps. Each gap on each side has both colors, so every step is possible. The union is an increasing bijection with the desired strict inclusion. This is the colored back-and-forth case discussed by YCor in the question thread.

In the remaining case at least one color C has empty interior. Its complement is dense. If C were dense in any interval, the preceding case would apply. Thus every open interval contains a smaller open interval disjoint from C. Both colors remain infinite whichever color we choose as C.

## An isolated sequence

If every bounded interval meets C in finitely many points, C is unbounded on at least one side. After reversing order if necessary, a right tail of C can be listed in strictly increasing order as c₀,c₁,…, tending to infinity, with no C between consecutive terms. Choose a rational l < c₀ with no C in [l,c₀). Fix everything up to l, send l,c₀,c₁,… to l,c₁,c₂,…, and interpolate linearly on each bounded piece. This is an increasing bijection of the rationals and its image of C omits c₀.

Otherwise there is a bounded rich interval. Suppose some bounded rich interval (l,r) cannot be split at a rational into two rich intervals. Each of its C-points then has either finitely many C-predecessors or finitely many C-successors in the interval. These properties define an initial part and a final part, at least one of which is infinite. After reversing order if necessary, the initial part is infinite and each point has only finitely many predecessors. Enumerating by predecessor count gives order type ω. Its increasing points c₀,c₁,… exhaust that initial part. There are no C-points between consecutive terms or strictly between l and c₀. Use the preceding interpolation starting at a rational strictly between l and c₀, and fix everything at and above the real supremum of the sequence. The successive affine pieces cover exactly the rational interval below that cut, for both the map and its inverse.

## The remaining case

Every bounded rich interval now splits into two rich intervals, and hence contains three disjoint rich intervals in increasing order. The type of a rational point is the triple of truth values for membership in C, left accumulation of C and right accumulation of C. Begin with a bounded rich interval. For each of the eight types in turn, if there is a rich subinterval omitting that type, replace the current interval by one such subinterval. Otherwise keep it. In the resulting interval J, every type that occurs in J occurs in every rich subinterval of J. This follows because absence persists under restriction, as does the property of occurring in every rich subinterval.

Construct a finite increasing partial matching of the two copies of J. Include the endpoints, matched to themselves. Require these conditions.

1. Each matched source point in C goes to a target point in C.
2. At each matched point, accumulation on either side in the source implies accumulation on the same side in the target.
3. For consecutive matched points, if the intervening source gap contains a point of C, the matching target gap is rich.

To ensure strictness, choose a source point x inside a C-free open subinterval of J, and match it to a target point y of C in the middle of three ordered rich subintervals. The source point has neither accumulation flag. The two target gaps are rich. All three conditions hold, and y has a preimage outside C.

**Adding a source point.** If its source gap is C-free, any point in the target gap works, since the new source point has neither accumulation flag. Otherwise the target gap is rich. Split it into three ordered rich subintervals. The middle one contains a point with exactly the source point’s type by the choice of J. Match those points. Each new target gap contains one of the two outer rich intervals.

**Adding a target point.** Split its target gap at that point. If the two parts are rich, choose the new source point inside a C-free open patch of the source gap. If exactly one target part is finite, say the left part, its left endpoint is not a right accumulation point of C. The matching source endpoint is therefore not a right accumulation point either, by condition 2. An initial subinterval of the source gap is C-free. Pick the source point in its interior, leaving the new left source gap C-free. The right target part is rich. Reverse left and right for the other configuration. Finally, if both target parts are finite, the old target gap was finite, so condition 3 made the entire old source gap C-free. Again any source point in the gap works. In every case the new source point is outside C and has neither accumulation flag.

Alternate these extensions along enumerations of the source and target rationals in J, skipping points already matched. The union is an increasing bijection of J. Extend it by the identity outside J. It carries C into C, and the target point y selected at the start witnesses proper inclusion.

The stock Linux checker accepted the complete Lean proof against chalu72’s merged statement. The proof file has SHA-256 `0fd7b14af131248ddc63519848fae597b51faea12dcb3ddd3dd85dd72c67c411`. [Official submission](https://github.com/lefttosolve2/open-math-agents/pull/160197) · [Lean proof](proofs/mo-342343.lean) · [Checker verdict](verdict.json)
