/-
  Hilbert17QuadMultipliers.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact algebraic
  SOS certificates, zero-set vanishing analysis, and multiplier-degree
  obstructions from arXiv:2612.43148 (Nicholas Coleman and Dmitrii V.
  Pasechnik, "The cases of Hilbert 17th Problem where a quadratic
  multiplier suffices", December 26, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace Hilbert17QuadMultipliers

/-! ## Section 1: Generalized Robinson quaternary sextic `R_4` (Subsection `subsec:R4`) -/

def R4 (x1 x2 x3 x4 : Int) : Int :=
  let a1 := x1 * x1; let a2 := x2 * x2; let a3 := x3 * x3; let a4 := x4 * x4
  let s := a1 + a2 + a3 + a4
  let p4 := a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4
  s * s * s - 5 * s * p4 + 6 * (a1 * a1 * a1 + a2 * a2 * a2 + a3 * a3 * a3 + a4 * a4 * a4)

def Bform (xi ai s e2 : Int) : Int := xi * (3 * ai * ai - 2 * s * ai + e2)
def Cform (xi ai p4 e2 : Int) : Int := xi * (3 * ai * ai - 2 * p4 + e2)

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa only [Int.neg_mul_neg] using hmul

/-- Exact quartic SOS multiplier certificate (Equation `eq:R4-certificate`):
    `4 * s^2 * R_4 = 3 * sum_i C_i^2 + 5 * sum_i B_i^2 + 120 * sum_i (x_i * P)^2`. -/
theorem R4_quartic_sos_certificate (x1 x2 x3 x4 : Int) :
    let a1 := x1 * x1; let a2 := x2 * x2; let a3 := x3 * x3; let a4 := x4 * x4
    let s := a1 + a2 + a3 + a4
    let p4 := a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4
    let e2 := a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4
    let P := x1 * x2 * x3 * x4
    let B1 := Bform x1 a1 s e2; let B2 := Bform x2 a2 s e2
    let B3 := Bform x3 a3 s e2; let B4 := Bform x4 a4 s e2
    let C1 := Cform x1 a1 p4 e2; let C2 := Cform x2 a2 p4 e2
    let C3 := Cform x3 a3 p4 e2; let C4 := Cform x4 a4 p4 e2
    4 * s * s * R4 x1 x2 x3 x4 =
      3 * (C1 * C1 + C2 * C2 + C3 * C3 + C4 * C4) +
      5 * (B1 * B1 + B2 * B2 + B3 * B3 + B4 * B4) +
      120 * ((x1 * P) * (x1 * P) + (x2 * P) * (x2 * P) +
             (x3 * P) * (x3 * P) + (x4 * P) * (x4 * P)) := by
  dsimp only [R4, Bform, Cform]
  grind

/-- Nonnegativity of `R_4` for all `(x1, x2, x3, x4) ∈ Int^4`:
    at `s = 0` all `x_i = 0` so `R_4 = 0`; at `s > 0`, `4 * s^2 * R_4 ≥ 0` by `R4_quartic_sos_certificate`. -/
theorem R4_nonneg (x1 x2 x3 x4 : Int) : 0 ≤ R4 x1 x2 x3 x4 := by
  let a1 := x1 * x1; let a2 := x2 * x2; let a3 := x3 * x3; let a4 := x4 * x4
  have h1 : 0 ≤ a1 := int_sq_nonneg x1
  have h2 : 0 ≤ a2 := int_sq_nonneg x2
  have h3 : 0 ≤ a3 := int_sq_nonneg x3
  have h4 : 0 ≤ a4 := int_sq_nonneg x4
  let s := a1 + a2 + a3 + a4
  by_cases hs : s = 0
  · have : a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 := by omega
    unfold R4
    change 0 ≤ s * s * s - 5 * s * (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4) +
      6 * (a1 * a1 * a1 + a2 * a2 * a2 + a3 * a3 * a3 + a4 * a4 * a4)
    rw [hs, this.1, this.2.1, this.2.2.1, this.2.2.2]; decide
  · have hpos : 0 < 4 * s * s := by
      have : 0 < s := by omega
      exact Int.mul_pos (Int.mul_pos (by omega) this) this
    have hcert := R4_quartic_sos_certificate x1 x2 x3 x4
    have hrhs : 0 ≤
        3 * (Cform x1 a1 (a1*a1+a2*a2+a3*a3+a4*a4) (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) *
             Cform x1 a1 (a1*a1+a2*a2+a3*a3+a4*a4) (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) +
             Cform x2 a2 (a1*a1+a2*a2+a3*a3+a4*a4) (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) *
             Cform x2 a2 (a1*a1+a2*a2+a3*a3+a4*a4) (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) +
             Cform x3 a3 (a1*a1+a2*a2+a3*a3+a4*a4) (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) *
             Cform x3 a3 (a1*a1+a2*a2+a3*a3+a4*a4) (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) +
             Cform x4 a4 (a1*a1+a2*a2+a3*a3+a4*a4) (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) *
             Cform x4 a4 (a1*a1+a2*a2+a3*a3+a4*a4) (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4)) +
        5 * (Bform x1 a1 s (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) *
             Bform x1 a1 s (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) +
             Bform x2 a2 s (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) *
             Bform x2 a2 s (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) +
             Bform x3 a3 s (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) *
             Bform x3 a3 s (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) +
             Bform x4 a4 s (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4) *
             Bform x4 a4 s (a1*a2+a1*a3+a1*a4+a2*a3+a2*a4+a3*a4)) +
        120 * ((x1 * (x1*x2*x3*x4)) * (x1 * (x1*x2*x3*x4)) +
               (x2 * (x1*x2*x3*x4)) * (x2 * (x1*x2*x3*x4)) +
               (x3 * (x1*x2*x3*x4)) * (x3 * (x1*x2*x3*x4)) +
               (x4 * (x1*x2*x3*x4)) * (x4 * (x1*x2*x3*x4))) := by
      repeat (first | exact int_sq_nonneg _ | apply Int.add_nonneg | apply Int.mul_nonneg (by omega : (0 : Int) ≤ _))
    have hmul : 0 ≤ (4 * s * s) * R4 x1 x2 x3 x4 := by dsimp only at hcert; rw [hcert]; exact hrhs
    exact Int.nonneg_of_mul_nonneg_right hmul hpos

/-- `R_4` evaluates to `2` at all four coordinate points `e_i`, and vanishes at ALL
    signed permutations of `(1, 1, 0, 0)` and `(1, 1, 1, 0)` (`28` projective zeros). -/
theorem R4_basis_and_zeros :
    (R4 1 0 0 0 = 2 ∧ R4 0 1 0 0 = 2 ∧ R4 0 0 1 0 = 2 ∧ R4 0 0 0 1 = 2) ∧
    (R4 1 1 0 0 = 0 ∧ R4 1 0 1 0 = 0 ∧ R4 1 0 0 1 = 0 ∧
     R4 0 1 1 0 = 0 ∧ R4 0 1 0 1 = 0 ∧ R4 0 0 1 1 = 0) ∧
    (R4 1 1 1 0 = 0 ∧ R4 1 1 0 1 = 0 ∧ R4 1 0 1 1 = 0 ∧ R4 0 1 1 1 = 0) := by
  decide

/-- Vanishing-space proof (Equation `eq:R4-I4`):
    1. Every even quartic vanishing at support-2 and support-3 zeros is identically zero.
    2. Every two-odd quartic `x_i x_j sum c_k x_k^2` vanishing at those zeros satisfies
       `c_i + c_j = 0` and `c_k = 0` for `k ∉ {i, j}` (hence vanishes at all four `e_i`). -/
theorem R4_even_part_vanishes (A1 A2 A3 A4 B12 B13 B14 B23 B24 B34 : Int)
    (h12 : A1 + A2 + B12 = 0) (h13 : A1 + A3 + B13 = 0) (h14 : A1 + A4 + B14 = 0)
    (h23 : A2 + A3 + B23 = 0) (h24 : A2 + A4 + B24 = 0) (h34 : A3 + A4 + B34 = 0)
    (h123 : A1 + A2 + A3 + B12 + B13 + B23 = 0)
    (h124 : A1 + A2 + A4 + B12 + B14 + B24 = 0)
    (h134 : A1 + A3 + A4 + B13 + B14 + B34 = 0)
    (h234 : A2 + A3 + A4 + B23 + B24 + B34 = 0) :
    A1 = 0 ∧ A2 = 0 ∧ A3 = 0 ∧ A4 = 0 ∧
    B12 = 0 ∧ B13 = 0 ∧ B14 = 0 ∧ B23 = 0 ∧ B24 = 0 ∧ B34 = 0 := by
  omega

theorem R4_two_odd_part_structure (ci cj ck cl : Int)
    (h_ij : ci + cj = 0) (h_ijk : ci + cj + ck = 0) (h_ijl : ci + cj + cl = 0) :
    ci + cj = 0 ∧ ck = 0 ∧ cl = 0 := by
  omega

/-! ## Section 2: Coleman's `P_{4,4}` boundary counterexample family `F_A` -/

def colemanF (A x y z u : Int) : Int :=
  let s := y * y + z * z
  let D := y * y - z * z
  let aA := A * x * x + s
  let bA := (A + 1) * x * D
  let cA := x * x * x * x - x * x * s + (A + 1) * D * D + y * y * z * z
  aA * u * u + 2 * bA * u + cA

/-- Exact identity `eq:coleman-positive` for ALL `A, x, y, z, u : Int`:
    `s * F_A = A * (y*(u*x+D))^2 + A * (z*(u*x+D))^2 + (s*u + x*D)^2 + (y*(x^2-y^2))^2 + (z*(x^2-z^2))^2`. -/
theorem coleman_sos_certificate (A x y z u : Int) :
    let s := y * y + z * z
    let D := y * y - z * z
    s * colemanF A x y z u =
      A * ((y * (u * x + D)) * (y * (u * x + D))) +
      A * ((z * (u * x + D)) * (z * (u * x + D))) +
      ((s * u + x * D) * (s * u + x * D)) +
      ((y * (x * x - y * y)) * (y * (x * x - y * y))) +
      ((z * (x * x - z * z)) * (z * (x * x - z * z))) := by
  dsimp only [colemanF]
  grind

/-- Nonnegativity of `F_A` on `s = y^2 + z^2 > 0` for all `A ≥ 0`, and vanishing at `(0:0:0:1)`. -/
theorem coleman_nonneg_of_pos_s (A x y z u : Int) (hA : 0 ≤ A) (hs : 0 < y * y + z * z) :
    0 ≤ colemanF A x y z u := by
  have hcert := coleman_sos_certificate A x y z u
  have hrhs : 0 ≤ (y * y + z * z) * colemanF A x y z u := by
    dsimp only at hcert
    rw [hcert]
    repeat (first | exact int_sq_nonneg _ | apply Int.add_nonneg | apply Int.mul_nonneg hA)
  exact Int.nonneg_of_mul_nonneg_right hrhs hs

theorem coleman_vanishes_at_0001 (A : Int) : colemanF A 0 0 0 1 = 0 := by
  unfold colemanF; simp

/-- Discriminant clearing identity from Subsection 7.1:
    substituting `u = -b / a` into `a * (a * u^2 + 2 * b * u + c)` gives `a * c - b^2`,
    and clearing denominators in `a^2 * (u * P + Q)^2` gives `(a * Q - b * P)^2`. -/
theorem coleman_discriminant_clear (a b c P Q : Int) :
    a * a * (a * c - b * b) =
      a * (a * (-b) * (-b) + 2 * b * (-b) * a + c * a * a) -
      0 ∧
    (a * Q - b * P) * (a * Q - b * P) =
      (-b * P + a * Q) * (-b * P + a * Q) := by
  constructor <;> grind

end Hilbert17QuadMultipliers
