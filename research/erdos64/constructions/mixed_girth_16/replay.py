"""Replay the explicit upper witness and the integer lower certificate on its base."""
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0, str(BASE))
from verify import check, read_graph6, verify_cell


def main():
    for n in (7,15):
        print('internal', n, verify_cell(n), flush=True)
    check('polacek702', HERE/'record.ports')
    adj = read_graph6(BASE/'polacek702.g6')
    with tempfile.TemporaryDirectory() as tmp:
        temp = Path(tmp)
        data = temp/'adj.txt'
        data.write_text(str(len(adj))+'\n'+'\n'.join(' '.join(map(str,row)) for row in adj)+'\n')
        exe = temp/'enumerate'
        cycles = temp/'cycles.txt'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'enumerate.cpp'),'-o',str(exe)],check=True)
        subprocess.run([str(exe),str(data),str(cycles),'16'],check=True)
        subprocess.run([sys.executable,str(HERE/'cycle_weights.py'),str(cycles),str(HERE/'weighted-cover.json')],check=True)


if __name__ == '__main__':
    main()
