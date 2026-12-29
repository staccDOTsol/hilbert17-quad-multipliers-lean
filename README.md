> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# hilbert17-quad-multipliers-lean

Standalone, zero-import Lean `4.37.1` formalization of exact algebraic sum-of-squares (SOS) certificates, vanishing-space structure, and discriminant-clearing identities from **arXiv:2612.43148** (Nicholas Coleman and Dmitrii V. Pasechnik, *"The cases of Hilbert 17th Problem where a quadratic multiplier suffices"*, December 26, 2026).

- **Author / Maintainer:** Jarett Dunn (`@staccoverflow`)
- **License:** MIT
- **Dependencies:** None (zero Mathlib, zero `Std`, zero `import` statements, zero `set_option`)
- **Lean Version:** `leanprover/lean4:v4.37.1` (`-DautoImplicit=false`)
- **Hygiene:** zero `sorry`, zero `native_decide`, zero custom axioms; all `10/10` theorems use only subsets of `[propext, Classical.choice, Quot.sound]`.

## Honest Scope

This file formalizes the core **integer polynomial identities, nonnegativity corollaries, vanishing-space linear algebra, and discriminant-clearing identities** from arXiv:2612.43148 over `Int`:

- Section 1 (`R4`, generalized Robinson quaternary sextic):
  - `int_sq_nonneg`: helper `0 <= x * x` for `x : Int`.
  - `R4_quartic_sos_certificate`: exact degree-10 identity `4 * s^2 * R_4 = 3 * sum C_i^2 + 5 * sum B_i^2 + 120 * sum (x_i * P)^2`.
  - `R4_nonneg`: `0 <= R_4 x1 x2 x3 x4` for all `(x1, x2, x3, x4) in Int^4`.
  - `R4_basis_and_zeros`: exact evaluations `R_4(e_i) = 2` and vanishing at the positive support-2 and support-3 representatives (covering all 28 signed projective zeros since `R_4` is even in each coordinate).
  - `R4_even_part_vanishes`: any even quartic vanishing on the support-2 and support-3 zeros is identically zero.
  - `R4_two_odd_part_structure`: any two-odd quartic `x_i x_j sum c_k x_k^2` vanishing on those zeros satisfies `c_i + c_j = 0` and `c_k = 0` for `k notin {i, j}`.
- Section 2 (`colemanF`, Coleman's `P_{4,4}` boundary family `F_A`):
  - `coleman_sos_certificate`: exact identity `s * F_A = A*(y*(u*x+D))^2 + A*(z*(u*x+D))^2 + (s*u+x*D)^2 + (y*(x^2-y^2))^2 + (z*(x^2-z^2))^2` for all `A, x, y, z, u : Int`.
  - `coleman_nonneg_of_pos_s`: `0 <= F_A` whenever `0 <= A` and `0 < y^2 + z^2`.
  - `coleman_vanishes_at_0001`: `F_A 0 0 0 1 = 0`.
  - `coleman_discriminant_clear`: denominator-clearing identities for `u = -b / a`.

It does **not** formalize the full real-algebraic-geometry classification theorem, Positivstellensatz machinery, or real-valued topology over `Real`.

## Theorems & Axiom Footprints

| Theorem | Axioms |
| --- | --- |
| `Hilbert17QuadMultipliers.R4_basis_and_zeros` | none (`0` axioms) |
| `Hilbert17QuadMultipliers.coleman_vanishes_at_0001` | `[propext]` |
| `Hilbert17QuadMultipliers.int_sq_nonneg` | `[propext, Classical.choice, Quot.sound]` |
| `Hilbert17QuadMultipliers.R4_quartic_sos_certificate` | `[propext, Classical.choice, Quot.sound]` |
| `Hilbert17QuadMultipliers.R4_nonneg` | `[propext, Classical.choice, Quot.sound]` |
| `Hilbert17QuadMultipliers.R4_even_part_vanishes` | `[propext, Classical.choice, Quot.sound]` |
| `Hilbert17QuadMultipliers.R4_two_odd_part_structure` | `[propext, Classical.choice, Quot.sound]` |
| `Hilbert17QuadMultipliers.coleman_sos_certificate` | `[propext, Classical.choice, Quot.sound]` |
| `Hilbert17QuadMultipliers.coleman_nonneg_of_pos_s` | `[propext, Classical.choice, Quot.sound]` |
| `Hilbert17QuadMultipliers.coleman_discriminant_clear` | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Hilbert17QuadMultipliers.lean
shasum -a 256 -c SHA256SUMS.txt
```
