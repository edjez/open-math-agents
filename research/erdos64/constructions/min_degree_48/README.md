# Graphs of minimum degree three through order 48

Every nonempty finite simple graph on at most **48 vertices** with minimum degree at least three contains a cycle of length 4, 8, 16 or 32. The exhaustive native search covered all 48 possible longest-path orders, 10,760 starting chord pairs and 10,241,737,425 primary search calls. [Exhaustiveness argument](../min_degree_42/README.md) · [Rank induction](../min_degree_43/README.md)

The 4,001 successful worker records cover path orders 1–42 with serial searches and orders 43–48 with 573, 606, 640, 677, 713 and 750 ranks respectively. The native run closed all ranks, including the unsplit order-48 ranks 8 and 207. A Mac audit rebuilt the rank generator, reproduced all six ordered rank lists, and checked every recorded verdict and count. Mac builds also reproduced the three serial-versus-ranked controls, three ambient-48 serial cases and one rank at each of path orders 43–48.

The [replay archive](complete.tar.gz) includes the original worker records and the source bundle from order 47. Every C++ source hash matched the order-48 build manifest. Its SHA-256 is `2fea05e2151b65ddda91947e4f2b2faf351b1ce2e5ee2c3a4ae94b0d79ed3ff7`. Cedar retains a copy at `/output/erdos64-cap-48/replay.tar.gz`.

Run from this directory to repeat the archive audit.

```sh
python3 ../audit_ranked_archive.py complete.tar.gz
```

Rebuild both native executables and repeat the serial-versus-ranked controls.

```sh
mkdir -p /private/tmp/erdos64-order48-replay
tar -xOf complete.tar.gz source.tar.gz | tar -xz -C /private/tmp/erdos64-order48-replay
c++ -std=c++17 -O3 /private/tmp/erdos64-order48-replay/cedar-ranked/rank.cpp -o /private/tmp/erdos64-order48-replay/rank
c++ -std=c++17 -O3 /private/tmp/erdos64-order48-replay/cedar-ranked/verify_min_degree_paths.cpp -o /private/tmp/erdos64-order48-replay/serial
python3 /private/tmp/erdos64-order48-replay/cedar-ranked/control.py /private/tmp/erdos64-order48-replay/rank /private/tmp/erdos64-order48-replay/serial
```
