import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Ranks of truncations of block Pascal matrices

Michael Weiss asks for an index-based rank algorithm for arbitrary truncations
and a nontrivial upper bound. Source: https://mathoverflow.net/questions/284251
Credit: @Analyst-spec

A label is (block, local index), starting at zero. Block a has indices 0 through
n-a, as in the displayed six-by-six example. With rightShift = true we use
the right shift displayed in that example. With rightShift = false we follow
the separately printed binomial formula, which shifts the row index. The
exact rational algorithm covers both. The cut bound uses the displayed shift.
-/

namespace OMA.S_mo_284251

abbrev Label := ℕ × ℕ

def valid (n m : ℕ) (x : Label) : Prop :=
  x.1 ≤ m ∧ x.1 + x.2 ≤ n

def entry (rightShift : Bool) (r c : Label) : ℚ :=
  if rightShift then
    if c.1 ≤ r.1 ∧ r.1 ≤ c.1 + c.2 then
      (r.2.choose (c.1 + c.2 - r.1) : ℚ) else 0
  else
    if c.1 ≤ r.1 ∧ r.1 - c.1 ≤ r.2 then
      ((r.2 - (r.1 - c.1)).choose c.2 : ℚ) else 0

def truncation {u v : ℕ} (rightShift : Bool) (r : Fin u → Label)
    (c : Fin v → Label) : Matrix (Fin u) (Fin v) ℚ :=
  fun i j => entry rightShift (r i) (c j)

def clearAt {v : ℕ} (i : Fin v) (p w : Fin v → ℚ) : Fin v → ℚ :=
  w - (w i / p i) • p

/-- Count nonzero pivots by sweeping through the retained columns in input order. -/
def pivotCount {v : ℕ} : List (Fin v) → List (Fin v → ℚ) → ℕ
  | [], _ => 0
  | i :: is, ws =>
    match ws.find? (fun w => decide (w i ≠ 0)) with
    | none => pivotCount is ws
    | some p => pivotCount is (ws.map (clearAt i p)) + 1

def fromIndices {u v : ℕ} (rightShift : Bool) (r : Fin u → Label) (c : Fin v → Label) : ℕ :=
  pivotCount (List.finRange v)
    ((List.finRange u).map (fun i j => entry rightShift (r i) (c j)))

def topRows {u : ℕ} (r : Fin u → Label) (t : ℕ) : Finset (Fin u) :=
  Finset.univ.filter (fun i => (r i).1 < t)

def lateColumns {v : ℕ} (c : Fin v → Label) (t : ℕ) : Finset (Fin v) :=
  Finset.univ.filter (fun j => t < (c j).1)

def survivingDegrees {v : ℕ} (c : Fin v → Label) (t : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun j => (c j).1 ≤ t ∧ t ≤ (c j).1 + (c j).2)).image
    (fun j => (c j).1 + (c j).2)

theorem main :
    ∀ (n m : ℕ), m ≤ n → ∀ (u v : ℕ) (r : Fin u → Label) (c : Fin v → Label),
      Function.Injective r → Function.Injective c →
      (∀ i, valid n m (r i)) → (∀ j, valid n m (c j)) →
      (∀ rightShift : Bool, (truncation rightShift r c).rank = fromIndices rightShift r c) ∧
      (∀ t : ℕ, (truncation true r c).rank ≤
        (topRows r t).card + (survivingDegrees c t).card + (lateColumns c t).card) := by
  sorry

end OMA.S_mo_284251
