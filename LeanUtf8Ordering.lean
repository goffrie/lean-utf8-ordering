private theorem ByteArray.toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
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

@[local simp]
theorem List.toByteArray_toList (l : List UInt8) : l.toByteArray.toList = l := by
  simp [ByteArray.toList_eq_data_toList]

private theorem List.Lex.append_left (h : Lex r as bs) : ∀ s, Lex r (s ++ as) (s ++ bs)
  | [] => h
  | _ :: l => cons (append_left h l)

private inductive StrictLex [LT α] : (as : List α) → (bs : List α) → Prop
  | rel (h : a < b) : StrictLex (a :: as) (b :: bs)
  | cons (h : StrictLex as bs) : StrictLex (a :: as) (a :: bs)

private theorem StrictLex.cons_iff [LT α] [LE α] [Std.LawfulOrderLT α] {x : α} : StrictLex (x :: as) (x :: bs) ↔ StrictLex as bs := by
  grind [Std.LawfulOrderLT.lt_iff, StrictLex]

private theorem StrictLex.append_right [LT α] {as bs cs ds : List α} : StrictLex as bs → as ++ cs < bs ++ ds := by
  intro h
  induction h
  case rel => apply List.Lex.rel; assumption
  case cons => apply List.Lex.cons; assumption

private theorem utf8CPOrdered (x y : Char) : x < y → StrictLex (String.utf8EncodeChar x) (String.utf8EncodeChar y) := by
  intro h
  have ⟨x, hx⟩ := x
  have ⟨y, hy⟩ := y
  have ⟨x, hx'⟩ := x
  have ⟨y, hy'⟩ := y
  unfold String.utf8EncodeChar
  simp [UInt32.isValidChar, Nat.isValidChar] at hx hy
  have hx : x < 0x110000 := by omega
  have hy : y < 0x110000 := by omega
  simp! only [LT.lt, Char.lt] at h
  simp at *
  repeat' split
  any_goals
    -- clear simpler goals
    apply StrictLex.rel
    simp! only [LT.lt, UInt8.lt]
    simp +arith
    omega
  -- break down multi-byte cases
  rotate_right
  by_cases x / 262144 = y / 262144
  by_cases x / 4096 = y / 4096
  by_cases x / 64 = y / 64
  rotate_right
  by_cases x / 4096 = y / 4096
  by_cases x / 64 = y / 64
  rotate_right
  by_cases x / 64 = y / 64
  all_goals
    simp_all [StrictLex.cons_iff]
    apply StrictLex.rel
    simp! only [LT.lt, UInt8.lt]
    simp +arith
    omega

private theorem utf8OrderedFwd (x y : String) : x < y → x.toUTF8.toList < y.toUTF8.toList := by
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
    rename_i a l
    suffices [] ≠ String.utf8EncodeChar a by
      false_or_by_contra
      simp_all
    grind [String.utf8EncodeChar]
  | cons _ ih =>
    simp
    apply List.Lex.append_left
    assumption
  | rel =>
    simp
    apply StrictLex.append_right
    apply utf8CPOrdered
    assumption

theorem utf8Ordered (x y : String) : x < y ↔ x.toUTF8.toList < y.toUTF8.toList := by
  refine ⟨?_, ?_⟩
  · exact utf8OrderedFwd x y
  · intro h
    by_cases y < x
    · rename_i h2
      grind [utf8OrderedFwd y x h2]
    · grind

#print axioms utf8Ordered
