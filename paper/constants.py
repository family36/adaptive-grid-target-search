"""Arithmetic checks for the manuscript. No sampling or theorem proving."""
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Run without -O so that assertions are enabled.")

# Sections 2-4. The extrema here are bounds, not a discretization of delta.
n0, k0, c = 2**64, 2**56, F(1, 2**52)
assert 2**49 * 2**15 == n0 and c * 2**49 == F(1, 8)
assert 16 == c*k0 and 9+F(2, k0) <= 16
assert F(2, 3)**7 < F(1, 16)
assert (127*6)**2*5 < 2048**2 and 2048*F(1, 2**26) == F(1, 2**15)
e = F(1, k0) + F(4, 2**15)
assert e <= F(1, 2**12) and 2*e <= F(1, 1024)
assert F(1, 16) + e <= F(1, 8)
assert 16*128*F(1, 2**20) == F(1, 512)
assert F(8, 1024)+F(20, 1024)+F(2, 512) <= F(1, 32)
assert F(2, 32)-1 == -F(15, 16)
print("Area, separator, exceptions and word count passed")

# Section 6. The ceiling costs a factor at most (1+2^-74)^(3/2).
assert (47+64)*F(2, 3) == 74
assert (1+F(1, 2**74))**3 <= 4
n, k = 2**66, 2**76
assert c*n*k*(2**38) == n*n//16 == 2**128
assert F(n0, 2**54) == 2**10
assert F(1, 32*16*4*2**49) == F(1, 2**60)
assert 2-F(1, 3) == F(5, 3)
print("Window equality, final window loss and exponent passed")

# Appendix A. Use rational upper bounds for radicals and log_2(e).
assert (F(5, 2)+F(1, 6)/(1-F(1, 4)))**2 < 8
assert F(2, 3) < F(49, 60)**2 and F(17, 6)**2 > 8
assert 2*F(17, 6)/(1-F(49, 60)) < 32
r = F(71, 100)
assert r*r > F(1, 2) and 1+32/(1-r) < 112
assert r/(1-r) < F(5, 2) and r/(2*(1-r)**2) < F(9, 2)
assert F(2, 16)*(F(11, 2)*F(5, 2)+F(9, 2)) < 3
assert 112*16 < 2**11 and 3+24+1 == 28
assert 160**2*2**49 <= n0
assert 42**2 < 2**11 and 3*F(5, 2)*2**11 < 2**14
assert 2**35*(F(1, k0)+800*c) < F(1, 2**7)
assert 800 < 2**10 and (F(9, 5)-F(15, 16))*10 >= 2
print("Convex-position count and sequential probability passed")
