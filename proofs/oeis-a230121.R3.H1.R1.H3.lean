import OMAReductions.R_oeis_a230121_R3_H1_R1

-- Quadratic witnesses for 21 classes modulo 31.
-- Credit: @damred

open OMA.R_oeis_a230121_R3_H1_R1

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a230121_R3_H1_R1.H3 := by
  intro n k hlarge hk hres
  have hr : k % 31 = 0 ∨ k % 31 = 1 ∨ k % 31 = 2 ∨ k % 31 = 3 ∨ k % 31 = 6 ∨
      k % 31 = 7 ∨ k % 31 = 8 ∨ k % 31 = 9 ∨ k % 31 = 12 ∨ k % 31 = 13 ∨
      k % 31 = 15 ∨ k % 31 = 17 ∨ k % 31 = 18 ∨ k % 31 = 21 ∨ k % 31 = 22 ∨
      k % 31 = 23 ∨ k % 31 = 24 ∨ k % 31 = 27 ∨ k % 31 = 28 ∨ k % 31 = 29 ∨
      k % 31 = 30 := by omega
  have he : k = 31*(k/31-2) + (2*31 + k%31) := by omega
  rw [he] at hk
  generalize k % 31 = r at hr hk
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact family n (k/31-2) 31 62 93 333 290 186 728 710 682 2814 2900 713 2925 3000 hk (by decide)
  · exact family n (k/31-2) 31 63 93 419 466 186 714 680 682 2804 2880 713 2923 2996 hk (by decide)
  · exact family n (k/31-2) 31 64 124 556 618 248 1050 1108 589 2393 2428 651 2671 2740 hk (by decide)
  · exact family n (k/31-2) 31 65 0 62 128 217 903 936 744 3096 3220 775 3225 3356 hk (by decide)
  · exact family n (k/31-2) 31 68 93 449 536 186 774 800 682 3024 3350 713 3153 3486 hk (by decide)
  · exact family n (k/31-2) 31 69 186 802 860 310 1440 1668 465 2067 2296 589 2643 2966 hk (by decide)
  · exact family n (k/31-2) 31 70 93 461 564 186 798 850 682 3112 3550 713 3245 3694 hk (by decide)
  · exact family n (k/31-2) 31 71 124 534 570 248 1192 1428 589 2707 3108 651 3005 3468 hk (by decide)
  · exact family n (k/31-2) 31 74 124 556 618 248 1174 1386 589 2889 3540 651 3167 3852 hk (by decide)
  · exact family n (k/31-2) 31 75 186 864 998 310 1502 1818 465 2315 2878 589 2891 3548 hk (by decide)
  · exact family n (k/31-2) 31 77 124 582 678 248 1288 1668 589 2935 3654 651 3257 4074 hk (by decide)
  · exact family n (k/31-2) 31 79 93 519 716 186 976 1278 682 3434 4320 713 3607 4562 hk (by decide)
  · exact family n (k/31-2) 31 80 124 684 938 248 1306 1716 589 3001 3820 651 3343 4292 hk (by decide)
  · exact family n (k/31-2) 31 83 124 630 794 248 1384 1926 589 3163 4246 651 3509 4730 hk (by decide)
  · exact family n (k/31-2) 31 84 93 469 584 186 1062 1510 682 3708 5040 713 3885 5294 hk (by decide)
  · exact family n (k/31-2) 31 85 186 1058 1500 310 1660 2218 465 2583 3586 589 3247 4476 hk (by decide)
  · exact family n (k/31-2) 31 86 93 481 616 186 1086 1580 682 3796 5280 713 3977 5546 hk (by decide)
  · exact family n (k/31-2) 31 89 124 754 1140 248 1384 1926 589 3411 4938 651 3757 5422 hk (by decide)
  · exact family n (k/31-2) 31 90 124 684 938 248 1430 2058 589 3497 5188 651 3839 5660 hk (by decide)
  · exact family n (k/31-2) 31 91 0 62 180 217 1267 1846 744 4344 6340 775 4525 6606 hk (by decide)
  · exact family n (k/31-2) 31 92 93 593 938 186 1062 1510 682 4080 6102 713 4257 6356 hk (by decide)
