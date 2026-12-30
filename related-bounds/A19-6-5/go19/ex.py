from pathlib import Path
src=Path('strong.cpp').read_text()
pin='cerr<<"triangle "<<t<<" "<<i<<" "<<j<<" "<<u<<endl;'
assert src.count(pin)==1
src=src.replace(pin,'''cerr<<"triangle "<<t<<" "<<i<<" "<<j<<" "<<u;
        for(auto id:{i,j,u}) for(unsigned m:H[id].B)cerr<<" "<<m;
        cerr<<endl;''')
Path('recover.cpp').write_text(src)
