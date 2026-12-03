from fractions import Fraction

p = Fraction(183, 200)
rho = p**2 + (1 - p)**2
cosine_floor = (
    -(1 - p)
    + (1 - p) * p**2 * Fraction(7, 10)
    + (1 - p) * p**3 * Fraction(9, 10)
    + p**4 * Fraction(49, 50)
)

assert p**8 < Fraction(1, 2)
assert p**10 < Fraction(1, 2)
assert rho**10 < Fraction(1, 4)
assert cosine_floor == Fraction(14206906621, 20000000000)
assert cosine_floor > Fraction(71, 100)
assert cosine_floor * Fraction(18, 25) > Fraction(51, 100)
print("Thin-arc, recurrence and positive packet budgets passed exact checks.")

