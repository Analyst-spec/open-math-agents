import OMAStatements.S_mo_284251

/-!
The rank algorithm counts pivots. Clearing a nonzero pivot splits the old
row space into its pivot line and the span of the residual rows. At a cut t,
restrict to rows (a,j) with a ≥ t. Columns (b,k) with b ≤ t vanish there
if b+k < t. The remaining early columns depend only on b+k. Counting those
distinct sums, the later columns, and the rows above the cut gives the bound.

In the question's five-by-five example, t = 1 leaves two rows above the cut,
two distinct sums (1 and 2) and no later column. The minor on the first four
rows and columns 1, 2, 4, 5 (one-based) has determinant 1, so the rank is 4.

There is also a way to compute the rank one block at a time. For the displayed
right shift, represent a weighted combination of rows in blocks a ≥ b by
H_b = ∑ w_(a,j) x^(a-b) (1+x)^j. Its coefficient of x^k gives the output in
column (b,k). Start with U_(m+1) = 0. Descending in b, form V_b as x U_(b+1)
plus the span of (1+x)^j for the retained rows in block b. Let U_b be the
subspace of V_b whose coefficients at the selected k in block b vanish.
Inductively U_b consists exactly of the states reachable after imposing the
zero-output conditions in blocks b through m. Projecting V_b onto the current
selected coefficients therefore adds dim V_b - dim U_b independent conditions.
Their sum is the rank. For the printed row shift, replace multiplication by x
with f ↦ (f(x)-f(-1))/(1+x), which lowers positive powers of 1+x by one
and annihilates the constant. The same argument applies. The kernel proof
below certifies the pivot algorithm and the cut bound.
-/

open OMA.S_mo_284251
open Module Submodule

namespace OMA.PascalTruncation

def rowSpace {v : ℕ} (ws : List (Fin v → ℚ)) : Submodule ℚ (Fin v → ℚ) :=
  span ℚ {w | w ∈ ws}

lemma pivot_gain {v : ℕ} (i : Fin v) (ws : List (Fin v → ℚ)) (p : Fin v → ℚ)
    (hp : p ∈ ws) (hne : p i ≠ 0) :
    finrank ℚ (rowSpace ws) = finrank ℚ (rowSpace (ws.map (clearAt i p))) + 1 := by
  let W := rowSpace (ws.map (clearAt i p))
  let P := span ℚ ({p} : Set (Fin v → ℚ))
  have hpP : p ∈ P := Submodule.subset_span (Set.mem_singleton p)
  have hpW : p ∉ W := by
    have hk : W ≤ LinearMap.ker (LinearMap.proj i : (Fin v → ℚ) →ₗ[ℚ] ℚ) := by
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      change w i - w i / p i * p i = 0
      simp [hne]
    intro h
    exact hne (hk h)
  have heq : rowSpace ws = W ⊔ P := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro w hw
      have hclear : clearAt i p w ∈ W :=
        Submodule.subset_span (List.mem_map.mpr ⟨w, hw, rfl⟩)
      have h₁ : clearAt i p w ∈ W ⊔ P := (le_sup_left : W ≤ W ⊔ P) hclear
      have h₂ : p ∈ W ⊔ P := (le_sup_right : P ≤ W ⊔ P) hpP
      change w ∈ W ⊔ P
      simpa only [clearAt, sub_add_cancel] using
        (W ⊔ P).add_mem h₁ ((W ⊔ P).smul_mem (w i / p i) h₂)
    · have hpOld : p ∈ rowSpace ws := Submodule.subset_span hp
      apply sup_le
      · apply Submodule.span_le.mpr
        intro x hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        exact (rowSpace ws).sub_mem (Submodule.subset_span hw)
          ((rowSpace ws).smul_mem (w i / p i) hpOld)
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpOld)
  rw [heq]
  exact Submodule.finrank_sup_span_singleton hpW

lemma count_correct {v : ℕ} (cols : List (Fin v)) (ws : List (Fin v → ℚ))
    (hs : ∀ w ∈ ws, ∀ k, k ∉ cols → w k = 0) :
    finrank ℚ (rowSpace ws) = pivotCount cols ws := by
  induction cols generalizing ws with
  | nil =>
    have hb : rowSpace ws = ⊥ := by
      apply le_antisymm _ bot_le
      apply Submodule.span_le.mpr
      intro w hw
      change w = 0
      funext k
      exact hs w hw k (by simp)
    simp [hb, pivotCount]
  | cons i is ih =>
    cases h : ws.find? (fun w => decide (w i ≠ 0)) with
    | none =>
      have hz : ∀ w ∈ ws, w i = 0 := by simpa using List.find?_eq_none.mp h
      rw [pivotCount, h]
      apply ih
      intro w hw k hk
      by_cases hi : k = i
      · simpa [hi] using hz w hw
      · exact hs w hw k (by simp [hi, hk])
    | some p =>
      have hne : p i ≠ 0 := by simpa using List.find?_some h
      have hp : p ∈ ws := List.mem_of_find?_eq_some h
      rw [pivotCount, h, pivot_gain i ws p hp hne]
      congr 1
      apply ih
      intro w hw k hk
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
      by_cases hi : k = i
      · subst k
        change y i - y i / p i * p i = 0
        simp [hne]
      · have hk' : k ∉ i :: is := by simp [hi, hk]
        change y k - (y i / p i) * p k = 0
        simp [hs y hy k hk', hs p hp k hk']

lemma exact_rank {u v : ℕ} (s : Bool) (r : Fin u → Label) (c : Fin v → Label) :
    (truncation s r c).rank = fromIndices s r c := by
  let A := truncation s r c
  let ws := (List.finRange u).map A.row
  have hset : Set.range A.row = {w | w ∈ ws} := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    · intro hw
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hw
      exact ⟨i, hi⟩
  change A.rank = pivotCount (List.finRange v) ws
  rw [Matrix.rank_eq_finrank_span_row, hset]
  exact count_correct _ ws (fun _ _ k hk => (hk (List.mem_finRange k)).elim)

lemma rank_sum_le {u v : ℕ} (A B : Matrix (Fin u) (Fin v) ℚ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  have h : span ℚ (Set.range (A + B).col) ≤
      span ℚ (Set.range A.col) ⊔ span ℚ (Set.range B.col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change A.col j + B.col j ∈ span ℚ (Set.range A.col) ⊔ span ℚ (Set.range B.col)
    exact Submodule.add_mem_sup (Submodule.subset_span (Set.mem_range_self j))
      (Submodule.subset_span (Set.mem_range_self j))
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma cut_rank {u v : ℕ} (r : Fin u → Label) (c : Fin v → Label) (t : ℕ) :
    (truncation true r c).rank ≤
      (topRows r t).card + (survivingDegrees c t).card + (lateColumns c t).card := by
  classical
  let A := truncation true r c
  let T : Matrix (Fin u) (Fin v) ℚ := fun i j => if (r i).1 < t then A i j else 0
  let B : Matrix (Fin u) (Fin v) ℚ := fun i j => if (r i).1 < t then 0 else A i j
  have hsplit : A = T + B := by
    ext i j
    change A i j = T i j + B i j
    by_cases h : (r i).1 < t <;> simp [T, B, h]
  have htop : T.rank ≤ (topRows r t).card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have h : ¬ (r i).1 < t := by simpa [topRows] using hi
    funext j
    simp [Matrix.row, T, h]
  let g : (↥(survivingDegrees c t) ⊕ ↥(lateColumns c t)) → Fin u → ℚ
    | .inl d => fun i => if (r i).1 < t then 0 else
        if (r i).1 ≤ d.val then ((r i).2.choose (d.val - (r i).1) : ℚ) else 0
    | .inr j => B.col j.val
  have hspan : span ℚ (Set.range B.col) ≤ span ℚ (Set.range g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hlate : t < (c j).1
    · have hj : j ∈ lateColumns c t := by simp [lateColumns, hlate]
      exact Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩
    · have hearly : (c j).1 ≤ t := Nat.le_of_not_gt hlate
      by_cases hd : t ≤ (c j).1 + (c j).2
      · have hd' : (c j).1 + (c j).2 ∈ survivingDegrees c t :=
          Finset.mem_image.mpr ⟨j, by simp [hearly, hd], rfl⟩
        apply Submodule.subset_span
        refine ⟨Sum.inl ⟨_, hd'⟩, ?_⟩
        funext i
        change g (Sum.inl ⟨_, hd'⟩) i = B i j
        by_cases ht : (r i).1 < t
        · simp [g, B, ht]
        · have hc : (c j).1 ≤ (r i).1 := hearly.trans (Nat.le_of_not_gt ht)
          simp [g, B, ht, A, truncation, entry, hc]
      · have hz : B.col j = 0 := by
          funext i
          change B i j = 0
          by_cases ht : (r i).1 < t
          · simp [B, ht]
          · have hn : ¬ (r i).1 ≤ (c j).1 + (c j).2 := by omega
            simp [B, ht, A, truncation, entry, hn]
        rw [hz]
        exact zero_mem _
  have hbottom : B.rank ≤ (survivingDegrees c t).card + (lateColumns c t).card := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono hspan).trans (by simpa [Set.finrank] using finrank_range_le_card g)
  change A.rank ≤ _
  rw [hsplit]
  have hr := rank_sum_le T B
  omega

end OMA.PascalTruncation

theorem OMA.solution : type_of% @OMA.S_mo_284251.main := by
  intro n m _ u v r c _ _ _ _
  exact ⟨fun s => PascalTruncation.exact_rank s r c, fun t => PascalTruncation.cut_rank r c t⟩
