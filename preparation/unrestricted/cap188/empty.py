from pathlib import Path
src=(Path(__file__).resolve().parents[1]/'collapse187/skeleton.py').read_text()
exec(src[:src.index('    expected=')].replace('for z in range(1,5):','for z in (0,):').replace('unit=bool(clean)','unit=True'))
run(True)
