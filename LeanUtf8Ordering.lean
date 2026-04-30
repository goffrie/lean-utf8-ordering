theorem utf8Ordered (x y : String) : x < y ↔ x.toUTF8.toList < y.toUTF8.toList := by
  sorry

#print axioms utf8Ordered
