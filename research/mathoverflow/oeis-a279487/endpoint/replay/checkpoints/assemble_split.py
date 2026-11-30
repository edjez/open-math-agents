from pathlib import Path


def source(path):
    return "\n".join(
        line for line in path.read_text().splitlines()
        if not line.startswith(("import ", "#print axioms "))
    )


base = Path(__file__).resolve().parent
radius = source(base / "RadiusFast.lean")
radius = (
    radius[:radius.index("def countTail")]
    + radius[radius.index("def insertAll"):radius.index("set_option maxHeartbeats 0 in\ntheorem count_cert")]
    + "end CompactEndpoint"
)

print("import Mathlib")
print(source(base.parent / "SplitBridge.lean"))
print(source(base / "CompactBridge.lean"))
print(radius)
for name in ("SplitSoundness.lean", "SplitPilot.lean", "SplitTail.lean", "SplitEndpoint.lean"):
    print(source(base / name))
print('''
theorem a279487_endpoint :
    ∑ s ∈ (Finset.Icc 1 64674419).powerset.filter (fun t => ∑ i ∈ t, i^4 = 64674419),
      (-1 : ℤ)^s.card = 0 :=
  CompactEndpoint.endpoint_subset CompactEndpoint.endpoint_tail

#print axioms a279487_endpoint
''')
