from pathlib import Path
src=(Path(__file__).with_name('kfit.py')).read_text()
src=src.replace("    names.append(('K',s,0))","""    names.append(('K',s,0))
    if s in [133,135,137,139]:
        eqs.append({Kvars[s][0]:1,len(names):1,-1:Q(-16)})
        names.append(('C',s,0))""")
src=src.replace("name=('kfit-","name=('kfit2-")
exec(src)
