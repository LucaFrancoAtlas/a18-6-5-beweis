from pathlib import Path
src=Path('../Extra/Anchors.txt').read_text().splitlines()[24624:]
assert len(src)==8832
for i in range(12):
 with open(f'Page{i:02}.lean','w') as f:
  print('import A18.Basic\nnamespace AC\nopen A18',file=f)
  for n in range(i*8,min(92,i*8+8)):
   L=[list(map(int,l.split()))[2:17] for l in src[n*96:(n+1)*96]]
   print(f'def page{n:02} : List Code := [\n  '+',\n  '.join(map(str,L))+']',file=f)
  print('end AC',file=f)
with open('Lookup.lean','w') as f:
 for i in range(12):print(f'import Page{i:02}',file=f)
 print('namespace AC\nopen A18\ndef pages : List (List Code) := ['+', '.join(f'page{i:02}' for i in range(92))+']',file=f)
 print('''def backup : Code := '''+str(list(map(int,src[0].split()))[2:17]),file=f)
 print('''def fetch (i : Nat) : Code :=
  (pages[i/96]?.getD [backup])[i%96]?.getD backup
example : fetch 0 = backup := by decide +kernel
example : fetch 8832 = backup := by decide +kernel
end AC''',file=f)
