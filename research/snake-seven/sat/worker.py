"""Run one canonical two-ended hypercube instance, keeping completed binary LRAT."""
import argparse, hashlib, json, os, pathlib, shutil, subprocess, time
from residual import build

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('id', type=int)
p.add_argument('outdir', type=pathlib.Path)
p.add_argument('--seconds', type=int, default=120)
p.add_argument('--solver', default=shutil.which('cadical'))
p.add_argument('--manifest', type=pathlib.Path, default=pathlib.Path(__file__).with_name('paired7.tsv'))
p.add_argument('--dim', type=int, default=7)
p.add_argument('--edges', type=int, default=51)
a = p.parse_args()
if not a.solver: p.error('provide --solver or install cadical in PATH')
row = a.manifest.read_text().splitlines()[a.id].split()
assert int(row[0]) == a.id
prefix, suffix = [list(map(int, x.split(','))) for x in row[1:]]
job = a.outdir / f'q{a.dim}-{a.edges}-pair{a.id:03d}'
job.mkdir(parents=True, exist_ok=True)
metadata = job / 'result.json'
if metadata.exists():
    print(metadata.read_text(), end='')
    raise SystemExit(0)
cnf = job / 'problem.cnf'
formula, reachable = build(a.dim, a.edges, cnf, prefix, 0, suffix)
trace = job / 'attempt.lrat'
command = [a.solver, '-t', str(a.seconds), '--lrat', str(cnf), str(trace)]
t = time.monotonic()
with (job / 'solver.log').open('w') as stream:
    status = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT).returncode
log = (job / 'solver.log').read_text()
if status == 20 and 's UNSATISFIABLE' in log:
    trace.rename(job / 'proof.lrat')
    result = 'UNSAT'
elif status == 10 and 's SATISFIABLE' in log:
    result = 'SAT'
elif status == 0 and 's UNKNOWN' in log:
    result = 'UNKNOWN'
else:
    raise RuntimeError(f'Unexpected solver status {status}; inspect {job}/solver.log')
if trace.exists(): trace.unlink()
record = dict(id=a.id, status=result, seconds=round(time.monotonic()-t, 3),
              prefix=prefix, suffix=suffix, reachable=len(reachable), variables=formula.last,
              clauses=len(formula.clauses), cnf_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest(),
              solver=subprocess.check_output([a.solver, '--version'], text=True).strip())
if result == 'UNSAT':
    record['lrat_bytes'] = (job / 'proof.lrat').stat().st_size
serialized = json.dumps(record, sort_keys=True) + '\n'
destination = metadata if result in ('UNSAT','SAT') else job / 'incomplete.json'
staging = job / 'summary.tmp'
staging.write_text(serialized)
os.replace(staging, destination)
print(serialized, end='', flush=True)
