from pathlib import Path
src=(Path(__file__).with_name('shape2.py')).read_text()
src=src.replace('exec(src)',"""src=src.replace('for j in T):continue','for j in I):continue').replace('(j!=r and edge(i,j)not in A)','(edge(i,j)not in A)')
exec(src)""")
src=src.replace("if result!='survives':continue","""if result!='survives':continue
                if z and n in (1,2,3) and sum(count.values())<8:
                    print('A',A,'C',C,'ext',ext,'miss',miss)""")
exec(src)
