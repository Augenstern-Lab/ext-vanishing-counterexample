# Numerical checks

Run `python -B experiments/verify_all.py` at the project root with Python 3.10+ and Node.js. Assertions must stay enabled. The [nine expected results](../certificates/) cover the rational control example, rank checks, two smaller constructions, signs and ranges, integer minors, and table calculations. The [separate AI audit calculation](../scripts/recompute.py) does not read the stored answers. A numerical check is not a proof for the whole family.

## The control algebra

[Böhmler and Marczinzik, Theorem 2.1](https://arxiv.org/pdf/2608.09701#page=8) is the source of the old algebra. The three integers in each term are the coefficient and two zero-based variable indices, alternating x and y. This release stores our canonical row basis of the rational quadratic relation space, ordered by leading monomial and normalized to primitive integer rows. The original relation ordering, Magma program and external PDF are not distributed. Row operations preserve the ideal over the rationals. This representation is not a claim about reduction at arbitrary primes.

Both exact calculations on this canonical basis give the pair (0,36). The first uses the tensor criterion. The second constructs a resolution fragment and computes Hom ranks. Both share the same mathematical input. With locally extracted UTF-8 text of the cited v1 article, the optional command `python -B experiments/bm_exact.py --text PATH_TO_TEXT` parses and normalizes the list before comparison. It does not evaluate code from the article. PDF text extraction quality can affect that optional check.

The five gap controls have length 2,596,231 + 4z. The equal-block main table has length 2,596,297. Use `node experiments/quartic_table.js` without gap flags for the latter. See [verification](../VERIFICATION.md) for scope.

The default checks require only files in this repository and the stated interpreters. The external text option is for readers who wish to make a separate comparison with the cited article. See [data and software terms](../THIRD_PARTY_NOTICES.md).
