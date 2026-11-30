# Zeros of the signed fourth-power partition coefficient

The [OEIS conjecture](https://oeis.org/A279487) says that the coefficient of $x^n$ in $\prod_{k\ge1}(1-x^{k^4})$ has its 1,040,799th and final zero at 64,674,419. The source reports tests through indices below 150 million.

Exact signed-integer enumeration reproduces all 1,040,799 zeros through 64,674,419, including the endpoint. A second enumeration proves that every coefficient from 64,674,420 through 1,000,000,000 is nonzero. The infinite tail is open.

Both programs start with polynomial 1 and insert a factor by subtracting the coefficient at the lower index in decreasing order. They truncate at the indicated bound. The exact run has only 89 factors, so every intermediate coefficient has absolute value at most $2^{89}$, within signed 128-bit arithmetic. The second run works modulo $2^{64}$ using unsigned subtraction. Each nonzero residue proves that its integer coefficient is nonzero. The two programs agree on the number and position of zeros in their overlapping range.

To reproduce the exact run, compile coeff.cpp with a C++17 compiler and run the program with argument 64674419. Compile nonzero.cpp with a C++17 compiler and run it with arguments 64674419 and 1000000000. Use -O3 for both builds. The second run requires approximately 8 GB of array memory. Both outputs are included.

Digits.lean proves a reusable way to read any coefficient of an unsigned sum of monomials from a single packed natural number. It applies whenever the chosen base is larger than the number of terms. The finite numerical results above come from the two native programs.

Bridge.lean connects the packed arithmetic test to the exact mathematical coefficient for every index. It proves the truncation at the largest relevant fourth power, the recurrence for both subset parities, and the absence of digit carries. It includes a kernel-checked example at index 788. The axiom audit for coefficient_of_test is in bridge.log.

SplitBridge.lean proves a second exact algorithm. It packs only the low fourth powers, looks up their coefficients in a binary tree of digit blocks, and enumerates the admissible subsets of the high fourth powers. The soundness theorem applies to any input satisfying the stated cutoff and table bounds. It includes a kernel-checked example and an axiom audit.
