"""Generate frozen Q30 reference numerators; SciPy is only used here."""
import json
from pathlib import Path
import scipy
from scipy.signal import firwin

def main():
    den = 1 << 30
    filters = []
    for taps in (15, 31, 63):
        for cutoff in (3500, 5000, 7000, 10000):
            half = [int(round(float(x) * den)) for x in firwin(taps, cutoff, fs=48000, window="hamming")[:taps//2]]
            center = den - 2*sum(half)
            filters.append({"id":f"fir-{taps}-{cutoff}", "taps":half+[center]+half[::-1], "cutoff_hz":cutoff})
    Path("reference.json").write_text(json.dumps({"format":"xilon-fir-fixture-1","scipy_design":scipy.__version__,"bits":30,"fs_hz":48000,"lo":-32768,"hi":32767,"filters":filters},indent=2)+"\n")
if __name__ == "__main__":
    main()
