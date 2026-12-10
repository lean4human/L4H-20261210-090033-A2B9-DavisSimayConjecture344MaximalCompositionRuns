import Mathlib

/-- A composition with a marked starting position for a maximal run. -/
def davisSimayMarkedRuns (n k ell : ℕ) : Type :=
  { mark : List ℕ × ℕ //
    let xs := mark.1
    let i := mark.2
    (∀ part ∈ xs, 0 < part) ∧
      xs.sum = n ∧
      i + ell ≤ xs.length ∧
      ((xs.drop i).take ell = List.replicate ell k) ∧
      (i = 0 ∨ xs[i - 1]? ≠ some k) ∧
      xs[i + ell]? ≠ some k }

/-- The white tiles to the left and right of the unique red unit tile. -/
def davisSimayOneRedTilings (m : ℤ) : Type :=
  { gaps : List ℕ × List ℕ //
    (∀ part ∈ gaps.1, 0 < part) ∧
      (∀ part ∈ gaps.2, 0 < part) ∧
      (gaps.1.sum : ℤ) + (gaps.2.sum : ℤ) = m }

noncomputable def davisSimayRunCount (n k ell : ℕ) : ℤ :=
  (Nat.card (davisSimayMarkedRuns n k ell) : ℤ)

noncomputable def davisSimayOneRedCount (m : ℤ) : ℤ :=
  (Nat.card (davisSimayOneRedTilings m) : ℤ)

/-- Davis–Simay Conjecture 3.44, with signed tiling indices. -/
def wishpool_target_prop : Prop :=
  ∀ n k ell : ℕ, 0 < k → 0 < ell →
    davisSimayRunCount n k ell =
      davisSimayOneRedCount ((n : ℤ) - (k : ℤ) * (ell : ℤ)) -
        2 * davisSimayOneRedCount ((n : ℤ) - ((ell : ℤ) + 1) * (k : ℤ)) +
        davisSimayOneRedCount ((n : ℤ) - ((ell : ℤ) + 2) * (k : ℤ))
