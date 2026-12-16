"""Build a minimal source archive and typeset it in an isolated directory."""
from pathlib import Path
import csv,gzip,hashlib,re,subprocess,tarfile,tempfile,sys,os,io
root=Path(__file__).resolve().parents[1]
paper=root/'paper'
out=root/'.runs'
out.mkdir(exist_ok=True)
archive=out/'qsr-arxiv.tar.gz'
def sha(file):return hashlib.sha256(file.read_bytes()).hexdigest()
def require(cond,message):
    if not cond:raise RuntimeError(message)
files={}
def add(f):
    if f.name in files:return
    require(f.is_file() and f.parent==paper and not f.is_symlink(),f)
    files[f.name]=f
    for part in re.findall(r'\\input\{([a-zA-Z0-9_-]+)\}',f.read_text()):
        add(paper/(part+'.tex'))
add(paper/'main.tex')
files['main.bbl']=paper/'tmp/pdfs/main.bbl'
refs=set(re.findall(r'\\bibitem\{([^}]+)\}', files['main.bbl'].read_text()))
keys={k for f in files.values() for group in re.findall(r'\\cite(?:\[[^\]]+\])?\{([^}]+)\}',f.read_text()) for k in group.split(',')}
bibkeys=re.findall(r'@\w+\{\s*([^,]+),',(paper/'references.bib').read_text())
with (root/'records/checks/references.tsv').open() as stream:
    ledger=list(csv.DictReader(stream,delimiter='\t'))
ledgerkeys=[d['key'] for d in ledger]
require(keys==refs==set(bibkeys)==set(ledgerkeys) and len(ledgerkeys)==len(bibkeys)==len(refs) and refs,
        ('cites vs bbl',keys^refs,'bib vs bbl',set(bibkeys)^refs,'ledger vs bbl',set(ledgerkeys)^refs))
urls={line.split()[-1].lower() for line in subprocess.check_output(['pdfinfo','-url',str(paper/'main.pdf')],text=True).splitlines() if line.strip()}
for d in ledger:
    require(d['url'].lower() in urls,('missing reference URL',d['key']))
print('PASS citation keys, BibTeX, typeset bibliography and linked sources',len(refs))
content={name:f.read_bytes() for name,f in files.items()}
compan=root/'companion'
cited={fn for f in files.values() for fn in re.findall(r'\\texttt\{([a-z0-9]+\.csv)\}',f.read_text())}
require(len(cited)==7,cited)
for name in cited:content['anc/'+name]=(compan/'tables'/name).read_bytes()
content['anc/README.txt']=(root/'docs/coefficients.txt').read_bytes()
checkers=['read_tables.py','pencil.py','slow_rank.py']
for name in checkers:
    code=(compan/'checks'/name).read_text()
    code=re.sub(r"""parents\[1\]/['"]tables['"]""","parent",code)
    require("parents[" not in code,name)
    content['anc/'+name]=code.encode()
with archive.open('wb') as dest, gzip.GzipFile(filename='',fileobj=dest,mode='wb',mtime=0) as gz, tarfile.open(fileobj=gz,mode='w',format=tarfile.USTAR_FORMAT) as tf:
    for name,raw in sorted(content.items()):
        ti=tarfile.TarInfo(name)
        ti.size=len(raw)
        ti.mode=0o644
        tf.addfile(ti,io.BytesIO(raw))
print('Archive',archive.name,'SHA-256',sha(archive),'files',len(content),'ancillary tables',len(cited),'references',len(keys))
with tempfile.TemporaryDirectory(dir=out) as tmp:
    t=Path(tmp)
    with tarfile.open(archive) as tf:
        require(all(m.name in content and m.isfile() for m in tf.getmembers()),'unexpected member')
        tf.extractall(t,filter='data')
    for name in checkers:
        subprocess.run([sys.executable,'-B',name],cwd=t/'anc',check=True)
    print('PASS all three standalone algebra checks from the extracted archive')
    env=dict(os.environ,max_print_line='240')
    for key in ('TEXINPUTS','BIBINPUTS','BSTINPUTS','TEXMFOUTPUT'):env.pop(key,None)
    for i in range(1,5):
        log=out/f'arxiv-pass{i}.txt'
        with log.open('wb') as dest:
            subprocess.run(['pdflatex','-no-shell-escape','-interaction=nonstopmode','-file-line-error','-halt-on-error','main.tex'],cwd=t,stdout=dest,stderr=subprocess.STDOUT,env=env,check=True)
    for line in log.read_text().splitlines():
        if re.search(r'Overfull|Underfull|undefined|multiply defined|Missing character|Warning|Rerun to get',line):
            if line.strip()=='Package epstopdf Warning: Shell escape feature is not enabled.':
                print('No EPS figures.',line)
            else:raise RuntimeError(line)
    text=subprocess.check_output(['pdftotext','-layout','main.pdf','-'],cwd=t)
    orig=subprocess.check_output(['pdftotext','-layout',str(paper/'main.pdf'),'-'])
    require(text==orig,'extracted PDF text or layout changed')
    require((t/'main.aux').read_bytes()==(paper/'tmp/pdfs/main.aux').read_bytes(),'auxiliary data differ')
    print('PASS extracted archive, no BibTeX run, identical auxiliary labels and page-by-page text, pages',text.count(b'\x0c'))
    print('PDF text SHA-256',hashlib.sha256(text).hexdigest())
