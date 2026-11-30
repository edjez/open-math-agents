"""Print the exact standalone H1 Lean source from the modular proof files."""
from pathlib import Path
import subprocess
import sys

assembler = Path(__file__).resolve().parent / 'checkpoints' / 'assemble_split.py'
before = 'import Mathlib\n'
after = '#print axioms a279487_endpoint\n\n'
source = subprocess.check_output([sys.executable, str(assembler)], text=True)
if not source.startswith(before) or not source.endswith(after):
    raise ValueError('unexpected assembler output')
print('import OMAReductions.R_oeis_a279487_R1')
print(source[len(before):-len(after)], end='')
print('''theorem OMA.solution : OMA.R_oeis_a279487_R1.H1 := by
  change OMA.S_oeis_a279487.c 64674419 = 0
  exact a279487_endpoint''')
