# Modular values, logarithms, and Bertrand's conjectures

**Quanyu Tang, Lei Wu, Shenhao Xu**

Codex formalized the authors’ original informal proof in Lean 4, building on an earlier Doubao formalization.

## Results

- `Bertrand325.bertrand_main` proves that a rational basis of the chosen logarithms containing `θ = 2πi`, together with the jets `(J(q), DJ(q), D²J(q))` of one nome from each multiplicative-dependence class, is algebraically independent over `ℚ̄`. Here `D = q d/dq`, and the original nomes are nonzero algebraic numbers in the open unit disc.
- The same theorem computes all three transcendence degrees. With `k` representatives and `1 + r` basis elements, the field `K` of all original jets has transcendence degree `3k` over `ℚ̄`. Its compositum with the logarithmic field `F` has transcendence degree `1 + r + 3k` over `ℚ̄` and `3k` over `F`.
- `Bertrand325.bertrand_corollary` proves both of Bertrand’s conjectures as recorded in Waldschmidt’s Conjectures 3.24 and 3.25. A dependent tuple of jets has a multiplicatively dependent pair of nomes. Each irreducible rational relation between two modular values is a nonzero rational multiple of a cyclic modular polynomial, and the two nomes are multiplicatively dependent.

Both proofs take `OpenAIComparison76iiGeometric` as an explicit hypothesis. It states the lifting and submersion clauses of Theorem 7.6(ii), restricted to standard representatives in setting U at precision one. The proof uses actual elliptic and Kummer cohomology frames in a common comparison graph. Applying the same hypothesis to constant Kummer cohomology yields the logarithmic independence used in the elliptic argument. [OpenAI’s comparison paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/paper.pdf)

## Lean and Palomar

[Challenge.lean](Challenge.lean) specifies the two statements. [Solution.lean](Solution.lean) exposes their proofs from [ConditionalResults.lean](Bertrand325/ConditionalResults.lean). The two definition entries in [comparator.json](comparator.json) link the comparison hypothesis and the cyclic modular polynomial in the challenge to their full definitions in the solution. The permitted Lean axioms are `propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake comparator
```

The last command uses Linux and Bubblewrap. GitHub Actions builds the project, challenge, and solution and checks the axiom audit. The full Comparator replay runs separately from this workflow. The Lean version and dependency revisions are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). [Palomar submission instructions](https://palomar-registry.org/how-to-submit)

## License

The Lean code is licensed under Apache-2.0. The vendored libraries retain their upstream licenses and provenance. [License](LICENSE)
