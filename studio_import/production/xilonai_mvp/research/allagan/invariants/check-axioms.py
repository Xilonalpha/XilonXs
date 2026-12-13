import re
from pathlib import Path
def parse(file):
    return {n:set(a.strip() for a in b.split(','))
       for n,b in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",
                              Path(file).read_text(), re.S)}
a={}
for f in ['audit.log','base-iso.log','base-iso-threshold.log','glue.log','palette-iso.log','completion-lean.log']:
    assert 'error:' not in Path(f).read_text()
    a.update(parse(f))
prefix='XILONAI.FiniteTypeC.'
std={'propext','Classical.choice','Quot.sound'}
for k in ['signature_eq_iff_baseAtomIso','AtomIso.onPalette_preserves','PaletteIso.signature_eq']:
    assert a[prefix+k]==std
base=a[prefix+'type_C_at_threshold_all']
assert len(base)==45 and sum('native_decide' in x for x in base)==42 and base-std=={x for x in base if 'native_decide' in x}
for k in ['signature_eq_iff_baseAtomIso_at_threshold','signature_eq_iff_basePaletteIso_at_threshold']:
    assert a[prefix+k]==base
assert a['XILONAI.Completions.canonical_directions_not_conjugate'] <= std
assert all('sorryAx' not in v for v in a.values())
print('OK: structural proofs add no native dependencies; both threshold forms reuse 42; finite completion control uses only standard axioms.')
