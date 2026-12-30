set -eu
mkdir -p batch
python3 - <<'PY' >jobs
for j in range(10):
 for t,b in [(4,0),(3,0),(1,0),(1,1),(0,0),(2,0)]:
    print(t,b,j*9200,min((j+1)*9200,91167))
PY
xargs -P "${JOBS:-6}" -n 4 bash -c 'o=batch/"$1-$2-$3"; ./gen case"$1" "$2" "$3" "$4" "$o" <../base/links28/reps.txt >"$o".row 2>"$o".log' run <jobs
LC_ALL=C sort -k1,1n -k2,2n -k3,3n batch/*.row >rows.txt
wc -l rows.txt
