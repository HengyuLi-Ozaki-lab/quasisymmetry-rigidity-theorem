from pathlib import Path
import re,sys
def chunks(s,pref):
    lines=s.splitlines()
    emitted=[]
    i=0
    def split(line):
        nonlocal i
        assert line[0]=='('
        while len(line)>5000:
            stack=[];best=None
            for k,b in enumerate(line):
                if b=='(':stack.append(k)
                if b==')':
                    j=stack.pop()
                    if k-j<4400 and k-j>500 and (not best or k-j>best[0]):
                        best=(k-j,j,k+1)
            if not best:break
            _,j,k=best
            n=pref+str(i)
            i+=1
            emitted.append('noncomputable def '+n+' : Form65 := '+line[j:k])
            line=line[:j]+n+line[k:]
        return line
    for line in lines:
        if len(line)>5000:
            last=emitted.pop()
            cut=split(line.strip())
            emitted.append(last)
            emitted.append('  '+cut)
        else:emitted.append(line)
    return '\n'.join(emitted)+'\n'
for f in (sys.argv[1:] if __name__=="__main__" else []):
    p=Path(f+'W4h.lean')
    print(f)
    p.write_text(chunks(p.read_text(),f.lower()+'Bit'))
