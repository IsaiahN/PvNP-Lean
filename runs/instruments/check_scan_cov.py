import sys
sys.stdout.reconfigure(encoding='utf-8')

# allW12's def (Statement.lean:567): allW12 (f+1) lo = allW12 f lo && allW12 f (lo + 3^f)
# the covered-positions of allW12 f lo: {lo + sum(eps_k * 3^k for k<f) : eps in {0,1}^f}
def covered(f):
    return {sum(((e >> k) & 1) * (3 ** k) for k in range(f)) for e in range(1 << f)}

c11 = covered(11)
print('allW12 11 0 covered positions:', len(c11), 'max span:', max(c11) + 1,
      '(contiguous would be 2048 = 2^11)')
# the chunk at 2048: which of [2048, 4096) does allW12 11 2048 cover?
ch = {2048 + x for x in c11}
print('chunk at 2048 covers in [2048,4096):', len([x for x in ch if 2048 <= x < 4096]), 'of 2048')
# with the intended 2^f offsets, coverage would be contiguous [lo, lo+2^f)
print('=> the 3^f offset leaves gaps; the 32 chunks cover',
      len({2048 * k + x for k in range(32) for x in c11}), 'distinct of [0, 65536)')
