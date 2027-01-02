"""Generate small kernel reduction goals from untrusted permutation witnesses."""
from pathlib import Path
src=Path('Extra/Anchors.txt').read_text().splitlines()[24624:]
assert len(src)==8832
size=96
assert len(src)%size==0
names=[]
for start in range(0,len(src),size):
    name=f'Idx{start//size:03}'
    names.append(name)
    with open(f'A18/{name}.lean','w',encoding='utf-8') as f:
        print('import A18.IndexCore\nnamespace A18.CheckedIndex\nopen Witness\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192',file=f)
        print(f'private def refs{name} : List (Code × Code × Nat) := [',file=f)
        block=[]
        for row in src[start:start+size]:
            n,i,*rest=map(int,row.split())
            assert n==15 and len(rest)==31
            block.append(f'  ({rest[:n]}, {rest[n:]}, {i})')
        print(',\n'.join(block)+']',file=f)
        print(f'def {name} : Chunk := ⟨refs{name}, by decide +kernel, by decide +kernel⟩',file=f)
        print(f'#print axioms {name}\nend A18.CheckedIndex',file=f)
with open('A18/IndexData.lean','w',encoding='utf8') as f:
    for name in names:print(f'import A18.{name}',file=f)
    print('namespace A18.CheckedIndex\ndef pieces : List Chunk := [',file=f)
    print(', '.join(names)+']',file=f)
    print('''def index := contents pieces
theorem index_length : index.length = 8832 := by
  rw [index,contents_length]
  decide +kernel

theorem index_sound : ∀ F ∈ index, Represented F := contents_sound pieces
#print axioms index_length
#print axioms index_sound
end A18.CheckedIndex''',file=f)
