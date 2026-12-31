"""Damaged inputs must be rejected. Usage: python3 controls.py CHECKER classes.txt CERT_DIR
Works on temporary copies of a small class (class 2) and of the class list."""
import pathlib, random, subprocess, sys, tempfile
exe, classes, certs = sys.argv[1:4]
text = pathlib.Path(classes).read_text()
good = (pathlib.Path(certs) / '02.bin').read_bytes()

def run(cls, cert):
    # exit code 2 = PARTIAL: the selected class passed
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d); (d / 'c.txt').write_text(cls); (d / '02.bin').write_bytes(cert)
        r = subprocess.run([exe, str(d / 'c.txt'), str(d), '--only', '2'], capture_output=True, text=True)
        return r.returncode == 2, (r.stderr.strip().splitlines() or r.stdout.strip().splitlines())[-1]

rows = text.splitlines()
swapped = []                                   # an equivalent copy: exchange points 0 and 1
for b in map(int, rows[0].split()):
    swapped.append((b & ~3) | (b & 1) << 1 | (b >> 1 & 1))
flip = bytearray(good); flip[0] = (flip[0] + 1) % 34
many = bytearray(good); many[0] = 34
tests = {
 'a class is missing': ('\n'.join(rows[:-1]) + '\n', good),
 'a class is listed twice in disguise': ('\n'.join(rows[:-1] + [' '.join(map(str, sorted(swapped)))]) + '\n', good),
 'a class is not a packing': ('\n'.join(rows[:-1] + ['585 586 ' + ' '.join(rows[-1].split()[2:])]) + '\n', good),
 'a candidate moved to another group': (text, bytes(flip)),
 'a 35th group': (text, bytes(many)),
 'certificate cut off': (text, good[:-1]),
 'an extra byte': (text, good + b'\0'),
 'empty certificate': (text, b''),
}
passed, msg = run(text, good)
assert passed, msg
print('intact input accepted')
for name, (c, z) in tests.items():
    passed, msg = run(c, z)
    print(('ACCEPTED (BAD) ' if passed else 'rejected  ') + name + ' | ' + msg)
    assert not passed
# Random single-byte damage: accepted only if the altered grouping is itself valid.
random.seed(7); rejected = 0
for _ in range(20):
    z = bytearray(good); i = random.randrange(len(z)); z[i] = (z[i] + random.randrange(1, 34)) % 34
    rejected += not run(text, bytes(z))[0]
print(f'random group changes: {rejected} of 20 rejected (an accepted one is another valid grouping)')
