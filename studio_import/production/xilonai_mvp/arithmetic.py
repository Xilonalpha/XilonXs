"""Sparse dyadic arithmetic adapted from separation.py at 2b85896."""
def score(terms):
    if len(terms)>4096: raise ValueError('too many terms')
    for e,c in terms:
        if type(e) is not int or type(c) is not int or c.bit_length()>4096: raise ValueError('invalid term')
    terms=sorted(terms)
    cut=max(0,sum(abs(c) for e,c in terms)-1).bit_length()
    blocks=[]; prev=None; offset=0; subtotal=0
    for e,c in terms:
        if prev is None or e-prev>cut:
            if prev is not None: blocks.append(subtotal)
            offset=0; subtotal=c
        else:
            offset+=e-prev
            if offset>1000000: raise ValueError('dense block resource limit')
            subtotal+=c<<offset
        prev=e
    blocks.append(subtotal)
    top=next((v for v in reversed(blocks) if v),0)
    return {'sign':(top>0)-(top<0),'weight':sum(v.bit_count() for v in blocks) if all(c>=0 for e,c in terms) else None}
