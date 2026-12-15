import Target

private theorem DavisRuns.before_boundary (left right : List ℕ) (k : ℕ) :
    (left.length = 0 ∨ (left ++ right)[left.length - 1]? ≠ some k) ↔
      left.reverse.head? ≠ some k := by
  cases left with
  | nil => simp
  | cons a left =>
    rw [List.head?_reverse, List.getLast?_eq_getElem?, List.getElem?_append_left (by simp)]
    simp

private theorem DavisRuns.after_boundary (left right : List ℕ) :
    (left ++ right)[left.length]? = right.head? := by
  rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.head?_eq_getElem?]

private def DavisRuns.split (n k ell : ℕ) (hk : 0 < k) :
    davisSimayMarkedRuns n k ell ≃
      {g : davisSimayOneRedTilings ((n : ℤ) - (k : ℤ) * ell) //
        g.val.1.reverse.head? ≠ some k ∧ g.val.2.head? ≠ some k} where
  toFun mark := by
    rcases mark with ⟨⟨xs, i⟩, hp, hs, hf, hb, hl, hr⟩
    change i + ell ≤ xs.length at hf
    let left := xs.take i
    let right := xs.drop (i + ell)
    have hlen : left.length = i := by
      simp [left, Nat.min_eq_left (show i ≤ xs.length by omega)]
    have hsplit : xs = left ++ List.replicate ell k ++ right := by
      calc
        xs = xs.take (i + ell) ++ right := (List.take_append_drop _ _).symm
        _ = _ := by rw [List.take_add, hb]
    have hweight := congrArg List.sum hsplit
    rw [hs, List.sum_append, List.sum_append, List.sum_replicate, smul_eq_mul] at hweight
    refine ⟨⟨(left, right), fun a ha => hp a (List.mem_of_mem_take ha),
      fun a ha => hp a (List.mem_of_mem_drop ha), ?_⟩, ?_, ?_⟩
    · change (left.sum : ℤ) + (right.sum : ℤ) = (n : ℤ) - (k : ℤ) * ell
      have hz := congrArg (fun a : ℕ => (a : ℤ)) hweight
      simp only [Nat.cast_add, Nat.cast_mul] at hz
      have hm : (ell : ℤ) * k = (k : ℤ) * ell := mul_comm _ _
      omega
    · rw [← hlen, hsplit, List.append_assoc] at hl
      exact (DavisRuns.before_boundary _ _ _).mp hl
    · have hi : (left ++ List.replicate ell k).length = i + ell := by simp [hlen]
      change xs[i + ell]? ≠ some k at hr
      rwa [hsplit, ← hi, DavisRuns.after_boundary] at hr
  invFun gaps := by
    rcases gaps with ⟨⟨⟨left, right⟩, hleft, hright, hweight⟩, hl, hr⟩
    refine ⟨(left ++ List.replicate ell k ++ right, left.length), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_append, List.mem_replicate] at ha
      rcases ha with (h | ⟨_, rfl⟩) | h
      · exact hleft _ h
      · exact hk
      · exact hright _ h
    · apply Int.ofNat_inj.mp
      simp only [List.sum_append, List.sum_replicate, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
      change (left.sum : ℤ) + (right.sum : ℤ) = (n : ℤ) - (k : ℤ) * ell at hweight
      have hm : (ell : ℤ) * k = (k : ℤ) * ell := mul_comm _ _
      omega
    · simp
    · rw [List.append_assoc, List.drop_append_length]
      simpa only [List.length_replicate] using
        (List.take_append_length (l₁ := List.replicate ell k) (l₂ := right))
    · rw [List.append_assoc]
      exact (DavisRuns.before_boundary _ _ _).mpr hl
    · change (left ++ List.replicate ell k ++ right)[left.length + ell]? ≠ some k
      have hi : (left ++ List.replicate ell k).length = left.length + ell := by simp
      rwa [← hi, DavisRuns.after_boundary]
  left_inv mark := by
    rcases mark with ⟨⟨xs, i⟩, hp, hs, hf, hb, hl, hr⟩
    change i + ell ≤ xs.length at hf
    apply Subtype.ext
    apply Prod.ext
    · change xs.take i ++ List.replicate ell k ++ xs.drop (i + ell) = xs
      rw [← hb, ← List.take_add, List.take_append_drop]
    · change (xs.take i).length = i
      simp [Nat.min_eq_left (show i ≤ xs.length by omega)]
  right_inv gaps := by
    rcases gaps with ⟨⟨⟨left, right⟩, hp, hq, hw⟩, hl, hr⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change (left ++ List.replicate ell k ++ right).take left.length = left
      rw [List.append_assoc, List.take_append_length]
    · change (left ++ List.replicate ell k ++ right).drop (left.length + ell) = right
      simpa only [List.length_append, List.length_replicate] using
        (List.drop_append_length (l₁ := left ++ List.replicate ell k) (l₂ := right))

private def DavisRuns.reverseLeft (m : ℤ) :
    davisSimayOneRedTilings m ≃ davisSimayOneRedTilings m where
  toFun x := ⟨(x.val.1.reverse, x.val.2),
    fun a h => x.property.1 a (List.mem_reverse.mp h), x.property.2.1,
    by simpa using x.property.2.2⟩
  invFun x := ⟨(x.val.1.reverse, x.val.2),
    fun a h => x.property.1 a (List.mem_reverse.mp h), x.property.2.1,
    by simpa using x.property.2.2⟩
  left_inv x := Subtype.ext (Prod.ext (List.reverse_reverse _) rfl)
  right_inv x := Subtype.ext (Prod.ext (List.reverse_reverse _) rfl)

private def DavisRuns.swap (m : ℤ) :
    davisSimayOneRedTilings m ≃ davisSimayOneRedTilings m where
  toFun x := ⟨x.val.swap, x.property.2.1, x.property.1, by
    simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using x.property.2.2⟩
  invFun x := ⟨x.val.swap, x.property.2.1, x.property.1, by
    simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using x.property.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem DavisRuns.tilings_finite (m : ℤ) : Finite (davisSimayOneRedTilings m) := by
  let encode (g : davisSimayOneRedTilings m) : Composition m.toNat × Fin (m.toNat + 1) := by
    have hs : g.val.1.sum + g.val.2.sum = m.toNat := by
      have h := g.property.2.2
      rw [← Nat.cast_add] at h
      exact (Int.toNat_natCast _).symm.trans (congrArg Int.toNat h)
    let c : Composition m.toNat := {
      blocks := g.val.1 ++ g.val.2
      blocks_pos := by
        intro a h
        exact (List.mem_append.mp h).elim (g.property.1 a) (g.property.2.1 a)
      blocks_sum := (List.sum_append ..).trans hs }
    exact (c, ⟨g.val.1.length, by
      have hc := c.length_le
      rw [← Composition.blocks_length] at hc
      change (g.val.1 ++ g.val.2).length ≤ m.toNat at hc
      simp at hc
      omega⟩)
  apply Finite.of_injective encode
  intro a b h
  have hlist := congrArg (fun z => z.1.blocks) h
  have hlen := congrArg (fun z => z.2.val) h
  change a.val.1 ++ a.val.2 = b.val.1 ++ b.val.2 at hlist
  change a.val.1.length = b.val.1.length at hlen
  apply Subtype.ext
  apply Prod.ext
  · simpa [hlen] using congrArg (List.take a.val.1.length) hlist
  · simpa [hlen] using congrArg (List.drop a.val.1.length) hlist

private def DavisRuns.removeFirst (m : ℤ) (k : ℕ) (hk : 0 < k) :
    {g : davisSimayOneRedTilings m // g.val.1.head? = some k} ≃
      davisSimayOneRedTilings (m - k) where
  toFun g := by
    rcases g with ⟨⟨⟨left, right⟩, hleft, hright, hweight⟩, hhead⟩
    change left.head? = some k at hhead
    cases left with
    | nil => simp at hhead
    | cons a tail =>
      have ha : a = k := Option.some.inj hhead
      subst a
      change (((k :: tail).sum : ℕ) : ℤ) + (right.sum : ℤ) = m at hweight
      exact ⟨(tail, right), fun a h => hleft a (List.mem_cons_of_mem _ h), hright, by
        change (tail.sum : ℤ) + (right.sum : ℤ) = m - k
        simp only [List.sum_cons, Nat.cast_add] at hweight
        omega⟩
  invFun g := ⟨⟨(k :: g.val.1, g.val.2), by
    intro a h
    rcases List.mem_cons.mp h with rfl | h
    · exact hk
    · exact g.property.1 _ h
    , g.property.2.1, by
      have hw := g.property.2.2
      simp only [List.sum_cons, Nat.cast_add]
      omega⟩, rfl⟩
  left_inv g := by
    rcases g with ⟨⟨⟨left, right⟩, hleft, hright, hw⟩, hhead⟩
    change left.head? = some k at hhead
    rcases List.head?_eq_some_iff.mp hhead with ⟨tail, rfl⟩
    rfl
  right_inv _ := rfl

private theorem DavisRuns.removeFirst_right (m : ℤ) (k : ℕ) (hk : 0 < k)
    (g : {g : davisSimayOneRedTilings m // g.val.1.head? = some k}) :
    (DavisRuns.removeFirst m k hk g).val.2 = g.val.val.2 := by
  rcases g with ⟨⟨⟨left, right⟩, hleft, hright, hw⟩, hhead⟩
  change left.head? = some k at hhead
  rcases List.head?_eq_some_iff.mp hhead with ⟨tail, rfl⟩
  rfl

private def DavisRuns.removeSecond (m : ℤ) (k : ℕ) (hk : 0 < k) :
    {g : davisSimayOneRedTilings m // g.val.2.head? = some k} ≃
      davisSimayOneRedTilings (m - k) :=
  (DavisRuns.swap m).subtypeEquiv (fun _ => Iff.rfl) |>.trans
    (DavisRuns.removeFirst m k hk)

private def DavisRuns.removeBoth (m : ℤ) (k : ℕ) (hk : 0 < k) :
    {g : davisSimayOneRedTilings m // g.val.1.head? = some k ∧ g.val.2.head? = some k} ≃
      davisSimayOneRedTilings (m - k - k) :=
  (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun g : davisSimayOneRedTilings m => g.val.1.head? = some k)
    (fun g => g.val.2.head? = some k)).symm |>.trans
      (((DavisRuns.removeFirst m k hk).subtypeEquiv (fun g => by
        rw [DavisRuns.removeFirst_right])).trans (DavisRuns.removeSecond (m - k) k hk))

private theorem DavisRuns.count_neither {α : Type*} [Finite α] (p q : α → Prop) :
    (Nat.card {x // ¬p x ∧ ¬q x} : ℤ) = (Nat.card α : ℤ) -
      (Nat.card {x // p x} : ℤ) - (Nat.card {x // q x} : ℤ) +
      (Nat.card {x // p x ∧ q x} : ℤ) := by
  classical
  let := Fintype.ofFinite α
  let P := Finset.univ.filter p
  let Q := Finset.univ.filter q
  have hNeither : Finset.univ.filter (fun x => ¬p x ∧ ¬q x) =
      (Finset.univ : Finset α) \ (P ∪ Q) := by
    ext x
    simp [P, Q]
  have hBoth : Finset.univ.filter (fun x => p x ∧ q x) = P ∩ Q := by
    ext x
    simp [P, Q]
  have hTotal := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P ∪ Q))
  have hUnion := Finset.card_union_add_card_inter P Q
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, hNeither, hBoth]
  change (↑((Finset.univ : Finset α) \ (P ∪ Q)).card : ℤ) =
    ↑(Fintype.card α) - ↑P.card - ↑Q.card + ↑(P ∩ Q).card
  rw [Finset.card_univ] at hTotal
  omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n k ell hk _
  let m : ℤ := (n : ℤ) - (k : ℤ) * ell
  let := DavisRuns.tilings_finite m
  have e : davisSimayMarkedRuns n k ell ≃
      {g : davisSimayOneRedTilings m // g.val.1.head? ≠ some k ∧ g.val.2.head? ≠ some k} :=
    (DavisRuns.split n k ell hk).trans ((DavisRuns.reverseLeft m).subtypeEquiv
      (fun _ => Iff.rfl))
  unfold davisSimayRunCount davisSimayOneRedCount
  rw [Nat.card_congr e, DavisRuns.count_neither,
    Nat.card_congr (DavisRuns.removeFirst m k hk),
    Nat.card_congr (DavisRuns.removeSecond m k hk),
    Nat.card_congr (DavisRuns.removeBoth m k hk)]
  have h₁ : m - k = (n : ℤ) - ((ell : ℤ) + 1) * k := by dsimp [m]; ring
  have h₂ : m - k - k = (n : ℤ) - ((ell : ℤ) + 2) * k := by dsimp [m]; ring
  rw [h₂, h₁]
  ring
