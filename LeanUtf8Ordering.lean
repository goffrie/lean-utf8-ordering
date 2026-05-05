theorem rwListLT (x y : UInt8) : x :: xs < y :: ys ↔ x < y ∨ (x = y ∧ xs < ys) := List.cons_lex_cons_iff
theorem ByteArray.toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
  cases b with | mk data
  cases data with | mk l
  unfold toList
  conv in [] => change (l.take 0).reverse
  have bound : 0 ≤ l.length := by simp
  generalize 0 = i at bound
  induction h : (l.length - i) generalizing i with
  | zero =>
    unfold toList.loop
    rw [←ByteArray.size_data]
    grind
  | succ n ih =>
    unfold toList.loop
    rw [←ByteArray.size_data]
    unfold get!
    simp
    rw [getElem?_pos l i (by get_elem_tactic)]
    simp
    conv => enter [1, 2, 3]; rw [←List.reverse_reverse (l[i] :: _)]; simp
    grind

@[simp]
theorem ByteArray.toList_toByteArray (b : ByteArray) : b.toList.toByteArray = b := by
  ext1
  simp [ByteArray.toList_eq_data_toList]

@[simp]
theorem List.toByteArray_toList (l : List UInt8) : l.toByteArray.toList = l := by
  simp [ByteArray.toList_eq_data_toList]

theorem List.Lex.append_left (R : α → α → Prop) {t₁ t₂} (h : Lex R t₁ t₂) : ∀ s, Lex R (s ++ t₁) (s ++ t₂)
  | [] => h
  | _ :: l => cons (append_left R h l)

-- theorem lex_cons_iff {a : UInt8} : (a :: l₁) < (a :: l₂) ↔ l₁ < l₂ := by grind [List.cons_lex_cons_iff]
theorem nat_mod_lt_if_div_eq (a b : Nat) : a < b → a / m = b / m → a % m < b % m := by
  intro hlt hdiv
  rw [←(Nat.div_add_mod a m), ←(Nat.div_add_mod b m), hdiv] at hlt
  simp at hlt
  exact hlt
theorem utf8CPOrdered (x y : Char) : x < y → String.utf8EncodeChar x ++ xs < String.utf8EncodeChar y ++ ys := by
  intro h
  have ⟨x, hx⟩ := x
  have ⟨y, hy⟩ := y
  have ⟨x, hx'⟩ := x
  have ⟨y, hy'⟩ := y
  unfold String.utf8EncodeChar
  simp [UInt32.isValidChar, Nat.isValidChar] at hx hy
  have hx : x < 1114112 := by omega
  have hy : y < 1114112 := by omega
  simp! only [LT.lt, Char.lt] at h
  simp at *
  rename_i a b c d e f g h
  clear a b c d e f g h hx' hy'
  repeat' split
  any_goals (exfalso; grind only)
  all_goals simp
  all_goals try (
    apply List.Lex.rel
    simp! only [LT.lt, instLTUInt8, UInt8.lt]
    simp +arith
    grind only
  )
  rotate_right
  by_cases x / 262144 = y / 262144
  by_cases x / 4096 = y / 4096
  by_cases x / 64 = y / 64
  rotate_right
  by_cases x / 4096 = y / 4096
  by_cases x / 64 = y / 64
  rotate_right
  by_cases x / 64 = y / 64
  all_goals simp_all
  all_goals apply List.Lex.rel
  all_goals simp! only [LT.lt, instLTUInt8, UInt8.lt]
  all_goals simp +arith
  all_goals repeat rw [Nat.mod_eq_of_lt (b := 256) (by grind only)]
  all_goals simp +arith
  · grind => lia
  · grind => lia
  · grind => lia
  · apply nat_mod_lt_if_div_eq <;> grind => lia
  · grind => lia
  · grind => lia
  · apply nat_mod_lt_if_div_eq <;> grind => lia
  · apply nat_mod_lt_if_div_eq <;> grind => lia
  · grind => lia

theorem utf8OrderedFwd (x y : String) : x < y → x.toUTF8.toList < y.toUTF8.toList := by
  simp! only [LT.lt, String.instLT]
  simp
  intro h
  rw [←String.ofList_toList (s := x), ←String.ofList_toList (s := y)]
  generalize x.toList = x, y.toList = y at h
  simp
  unfold List.utf8Encode
  simp
  induction h with
  | nil =>
    simp! [String.utf8EncodeChar]
    repeat' split
    all_goals apply List.nil_lt_cons
  | cons _ ih =>
    simp
    apply List.Lex.append_left
    assumption
  | rel =>
    simp
    apply utf8CPOrdered
    assumption

theorem utf8Ordered (x y : String) : x < y ↔ x.toUTF8.toList < y.toUTF8.toList := by
  refine ⟨?_, ?_⟩
  · exact utf8OrderedFwd x y
  · intro h
    by_cases x ≤ y
    · grind
    · rename_i h2
      simp at h2
      grind [utf8OrderedFwd _ _ h2, List.lex_asymm]

#print axioms utf8Ordered
