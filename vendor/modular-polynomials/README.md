# Classical cyclic modular-polynomial dependency

This directory contains the 167-module import closure of four declarations from
Tianyi Peng's `fermats-last-theorem` project at commit
`9e5f05a13048588eeef806e16f4cb2161801bc8a`:

- `ModularCurve.exists_phiIrreducible`
- `ModularCurve.ModularPolynomialData.eval_E4_cube_div_discriminant_coset_eq_zero`
- `ModularCurve.transcendental_jq`
- `ModularCurve.card_primCosetReps_eq_dedekindPsi`

Source: https://github.com/TianyiPeng/fermats-last-theorem/tree/9e5f05a13048588eeef806e16f4cb2161801bc8a

License: Apache-2.0, retained in `LICENSE`. Original names and proof provenance
are retained. These are upstream proofs, not proofs newly authored for this project.

The import closure was ported to Lean 4.36.0-rc2 / the parent project's pinned
mathlib. Port changes are module/public-import/public-section headers, explicit
imports of polynomial derivatives and modular-form norm/trace translations,
metaprogram `meta` visibility, the scoped-extension write-log API, the updated
`isIntegral_algebraMap_iff` API, and visibility of the local `chainField`
definition used by a public theorem. No mathematical premises were added.
The four declarations and the descent of integral bivariate irreducibility were
built and their transitive axioms checked: only `propext`, `Classical.choice`,
and `Quot.sound` occur.

`transcendental_jq` concerns a formal Laurent series. It is not the
Mahler–Manin theorem about a complex modular value at an algebraic nome.
