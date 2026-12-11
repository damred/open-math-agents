import OMAReductions.R_oeis_a230121_R3_H1_R1

-- Quadratic witnesses for 10 classes modulo 19.
-- Credit: @damred

open OMA.R_oeis_a230121_R3_H1_R1

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1.H2 := by
  intro n k hlarge hk hres
  have hr : k % 19 = 1 ∨ k % 19 = 2 ∨ k % 19 = 3 ∨ k % 19 = 6 ∨ k % 19 = 7 ∨
      k % 19 = 11 ∨ k % 19 = 12 ∨ k % 19 = 15 ∨ k % 19 = 16 ∨ k % 19 = 17 := by omega
  have he : k = 19*(k/19-2) + (2*19 + k%19) := by omega
  rw [he] at hk
  generalize k % 19 = r at hr hk
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family n (k/19-2) 19 39 114 444 428 114 482 508 133 575 618 209 871 908 hk (by decide)
  · exact family n (k/19-2) 19 40 57 273 320 76 326 348 228 940 966 247 1031 1076 hk (by decide)
  · exact family n (k/19-2) 19 41 57 235 238 76 364 430 228 978 1048 247 1069 1158 hk (by decide)
  · exact family n (k/19-2) 19 44 57 297 380 76 358 420 228 1036 1174 247 1135 1304 hk (by decide)
  · exact family n (k/19-2) 19 45 114 516 580 114 554 670 133 659 814 209 1003 1204 hk (by decide)
  · exact family n (k/19-2) 19 49 57 311 420 76 364 430 228 1206 1594 247 1297 1704 hk (by decide)
  · exact family n (k/19-2) 19 50 57 273 320 76 402 530 228 1244 1694 247 1335 1804 hk (by decide)
  · exact family n (k/19-2) 19 53 57 335 488 76 396 510 228 1302 1858 247 1401 1988 hk (by decide)
  · exact family n (k/19-2) 19 54 57 297 380 76 434 618 228 1340 1966 247 1439 2096 hk (by decide)
  · exact family n (k/19-2) 19 55 114 658 948 114 696 1058 133 755 1068 209 1219 1778 hk (by decide)
