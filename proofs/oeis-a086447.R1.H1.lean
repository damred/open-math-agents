import OMAReductions.R_oeis_a086447_R1

-- Step oeis-a086447.R1.H1: hypothesis H1 of reduction oeis-a086447.R1.
-- The first 88 primes are pinned down by counting: each prime count is the previous one plus a
-- short count over the gap (`Nat.count_add`), and `Nat.nth_count` turns a count into an index.
-- Each n ≤ 20 then has its least k (2, 2, 6, 6, 6, 6, 4, 8, 4, 30, 7, 31, 37, 67, 22, 60, 46, 38,
-- 69, 13), and the divisibility is checked on the list of primes.

open OMA.S_oeis_a086447

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a086447_R1.H1 := by
  have c0 : Nat.count Nat.Prime 2 = 0 := by decide
  have c1 : Nat.count Nat.Prime 3 = 1 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, Nat.count_add, c0]; decide
  have c2 : Nat.count Nat.Prime 5 = 2 := by
    rw [show (5 : ℕ) = 3 + 2 by norm_num, Nat.count_add, c1]; decide
  have c3 : Nat.count Nat.Prime 7 = 3 := by
    rw [show (7 : ℕ) = 5 + 2 by norm_num, Nat.count_add, c2]; decide
  have c4 : Nat.count Nat.Prime 11 = 4 := by
    rw [show (11 : ℕ) = 7 + 4 by norm_num, Nat.count_add, c3]; decide
  have c5 : Nat.count Nat.Prime 13 = 5 := by
    rw [show (13 : ℕ) = 11 + 2 by norm_num, Nat.count_add, c4]; decide
  have c6 : Nat.count Nat.Prime 17 = 6 := by
    rw [show (17 : ℕ) = 13 + 4 by norm_num, Nat.count_add, c5]; decide
  have c7 : Nat.count Nat.Prime 19 = 7 := by
    rw [show (19 : ℕ) = 17 + 2 by norm_num, Nat.count_add, c6]; decide
  have c8 : Nat.count Nat.Prime 23 = 8 := by
    rw [show (23 : ℕ) = 19 + 4 by norm_num, Nat.count_add, c7]; decide
  have c9 : Nat.count Nat.Prime 29 = 9 := by
    rw [show (29 : ℕ) = 23 + 6 by norm_num, Nat.count_add, c8]; decide
  have c10 : Nat.count Nat.Prime 31 = 10 := by
    rw [show (31 : ℕ) = 29 + 2 by norm_num, Nat.count_add, c9]; decide
  have c11 : Nat.count Nat.Prime 37 = 11 := by
    rw [show (37 : ℕ) = 31 + 6 by norm_num, Nat.count_add, c10]; decide
  have c12 : Nat.count Nat.Prime 41 = 12 := by
    rw [show (41 : ℕ) = 37 + 4 by norm_num, Nat.count_add, c11]; decide
  have c13 : Nat.count Nat.Prime 43 = 13 := by
    rw [show (43 : ℕ) = 41 + 2 by norm_num, Nat.count_add, c12]; decide
  have c14 : Nat.count Nat.Prime 47 = 14 := by
    rw [show (47 : ℕ) = 43 + 4 by norm_num, Nat.count_add, c13]; decide
  have c15 : Nat.count Nat.Prime 53 = 15 := by
    rw [show (53 : ℕ) = 47 + 6 by norm_num, Nat.count_add, c14]; decide
  have c16 : Nat.count Nat.Prime 59 = 16 := by
    rw [show (59 : ℕ) = 53 + 6 by norm_num, Nat.count_add, c15]; decide
  have c17 : Nat.count Nat.Prime 61 = 17 := by
    rw [show (61 : ℕ) = 59 + 2 by norm_num, Nat.count_add, c16]; decide
  have c18 : Nat.count Nat.Prime 67 = 18 := by
    rw [show (67 : ℕ) = 61 + 6 by norm_num, Nat.count_add, c17]; decide
  have c19 : Nat.count Nat.Prime 71 = 19 := by
    rw [show (71 : ℕ) = 67 + 4 by norm_num, Nat.count_add, c18]; decide
  have c20 : Nat.count Nat.Prime 73 = 20 := by
    rw [show (73 : ℕ) = 71 + 2 by norm_num, Nat.count_add, c19]; decide
  have c21 : Nat.count Nat.Prime 79 = 21 := by
    rw [show (79 : ℕ) = 73 + 6 by norm_num, Nat.count_add, c20]; decide
  have c22 : Nat.count Nat.Prime 83 = 22 := by
    rw [show (83 : ℕ) = 79 + 4 by norm_num, Nat.count_add, c21]; decide
  have c23 : Nat.count Nat.Prime 89 = 23 := by
    rw [show (89 : ℕ) = 83 + 6 by norm_num, Nat.count_add, c22]; decide
  have c24 : Nat.count Nat.Prime 97 = 24 := by
    rw [show (97 : ℕ) = 89 + 8 by norm_num, Nat.count_add, c23]; decide
  have c25 : Nat.count Nat.Prime 101 = 25 := by
    rw [show (101 : ℕ) = 97 + 4 by norm_num, Nat.count_add, c24]; decide
  have c26 : Nat.count Nat.Prime 103 = 26 := by
    rw [show (103 : ℕ) = 101 + 2 by norm_num, Nat.count_add, c25]; decide
  have c27 : Nat.count Nat.Prime 107 = 27 := by
    rw [show (107 : ℕ) = 103 + 4 by norm_num, Nat.count_add, c26]; decide
  have c28 : Nat.count Nat.Prime 109 = 28 := by
    rw [show (109 : ℕ) = 107 + 2 by norm_num, Nat.count_add, c27]; decide
  have c29 : Nat.count Nat.Prime 113 = 29 := by
    rw [show (113 : ℕ) = 109 + 4 by norm_num, Nat.count_add, c28]; decide
  have c30 : Nat.count Nat.Prime 127 = 30 := by
    rw [show (127 : ℕ) = 113 + 14 by norm_num, Nat.count_add, c29]; decide
  have c31 : Nat.count Nat.Prime 131 = 31 := by
    rw [show (131 : ℕ) = 127 + 4 by norm_num, Nat.count_add, c30]; decide
  have c32 : Nat.count Nat.Prime 137 = 32 := by
    rw [show (137 : ℕ) = 131 + 6 by norm_num, Nat.count_add, c31]; decide
  have c33 : Nat.count Nat.Prime 139 = 33 := by
    rw [show (139 : ℕ) = 137 + 2 by norm_num, Nat.count_add, c32]; decide
  have c34 : Nat.count Nat.Prime 149 = 34 := by
    rw [show (149 : ℕ) = 139 + 10 by norm_num, Nat.count_add, c33]; decide
  have c35 : Nat.count Nat.Prime 151 = 35 := by
    rw [show (151 : ℕ) = 149 + 2 by norm_num, Nat.count_add, c34]; decide
  have c36 : Nat.count Nat.Prime 157 = 36 := by
    rw [show (157 : ℕ) = 151 + 6 by norm_num, Nat.count_add, c35]; decide
  have c37 : Nat.count Nat.Prime 163 = 37 := by
    rw [show (163 : ℕ) = 157 + 6 by norm_num, Nat.count_add, c36]; decide
  have c38 : Nat.count Nat.Prime 167 = 38 := by
    rw [show (167 : ℕ) = 163 + 4 by norm_num, Nat.count_add, c37]; decide
  have c39 : Nat.count Nat.Prime 173 = 39 := by
    rw [show (173 : ℕ) = 167 + 6 by norm_num, Nat.count_add, c38]; decide
  have c40 : Nat.count Nat.Prime 179 = 40 := by
    rw [show (179 : ℕ) = 173 + 6 by norm_num, Nat.count_add, c39]; decide
  have c41 : Nat.count Nat.Prime 181 = 41 := by
    rw [show (181 : ℕ) = 179 + 2 by norm_num, Nat.count_add, c40]; decide
  have c42 : Nat.count Nat.Prime 191 = 42 := by
    rw [show (191 : ℕ) = 181 + 10 by norm_num, Nat.count_add, c41]; decide
  have c43 : Nat.count Nat.Prime 193 = 43 := by
    rw [show (193 : ℕ) = 191 + 2 by norm_num, Nat.count_add, c42]; decide
  have c44 : Nat.count Nat.Prime 197 = 44 := by
    rw [show (197 : ℕ) = 193 + 4 by norm_num, Nat.count_add, c43]; decide
  have c45 : Nat.count Nat.Prime 199 = 45 := by
    rw [show (199 : ℕ) = 197 + 2 by norm_num, Nat.count_add, c44]; decide
  have c46 : Nat.count Nat.Prime 211 = 46 := by
    rw [show (211 : ℕ) = 199 + 12 by norm_num, Nat.count_add, c45]; decide
  have c47 : Nat.count Nat.Prime 223 = 47 := by
    rw [show (223 : ℕ) = 211 + 12 by norm_num, Nat.count_add, c46]; decide
  have c48 : Nat.count Nat.Prime 227 = 48 := by
    rw [show (227 : ℕ) = 223 + 4 by norm_num, Nat.count_add, c47]; decide
  have c49 : Nat.count Nat.Prime 229 = 49 := by
    rw [show (229 : ℕ) = 227 + 2 by norm_num, Nat.count_add, c48]; decide
  have c50 : Nat.count Nat.Prime 233 = 50 := by
    rw [show (233 : ℕ) = 229 + 4 by norm_num, Nat.count_add, c49]; decide
  have c51 : Nat.count Nat.Prime 239 = 51 := by
    rw [show (239 : ℕ) = 233 + 6 by norm_num, Nat.count_add, c50]; decide
  have c52 : Nat.count Nat.Prime 241 = 52 := by
    rw [show (241 : ℕ) = 239 + 2 by norm_num, Nat.count_add, c51]; decide
  have c53 : Nat.count Nat.Prime 251 = 53 := by
    rw [show (251 : ℕ) = 241 + 10 by norm_num, Nat.count_add, c52]; decide
  have c54 : Nat.count Nat.Prime 257 = 54 := by
    rw [show (257 : ℕ) = 251 + 6 by norm_num, Nat.count_add, c53]; decide
  have c55 : Nat.count Nat.Prime 263 = 55 := by
    rw [show (263 : ℕ) = 257 + 6 by norm_num, Nat.count_add, c54]; decide
  have c56 : Nat.count Nat.Prime 269 = 56 := by
    rw [show (269 : ℕ) = 263 + 6 by norm_num, Nat.count_add, c55]; decide
  have c57 : Nat.count Nat.Prime 271 = 57 := by
    rw [show (271 : ℕ) = 269 + 2 by norm_num, Nat.count_add, c56]; decide
  have c58 : Nat.count Nat.Prime 277 = 58 := by
    rw [show (277 : ℕ) = 271 + 6 by norm_num, Nat.count_add, c57]; decide
  have c59 : Nat.count Nat.Prime 281 = 59 := by
    rw [show (281 : ℕ) = 277 + 4 by norm_num, Nat.count_add, c58]; decide
  have c60 : Nat.count Nat.Prime 283 = 60 := by
    rw [show (283 : ℕ) = 281 + 2 by norm_num, Nat.count_add, c59]; decide
  have c61 : Nat.count Nat.Prime 293 = 61 := by
    rw [show (293 : ℕ) = 283 + 10 by norm_num, Nat.count_add, c60]; decide
  have c62 : Nat.count Nat.Prime 307 = 62 := by
    rw [show (307 : ℕ) = 293 + 14 by norm_num, Nat.count_add, c61]; decide
  have c63 : Nat.count Nat.Prime 311 = 63 := by
    rw [show (311 : ℕ) = 307 + 4 by norm_num, Nat.count_add, c62]; decide
  have c64 : Nat.count Nat.Prime 313 = 64 := by
    rw [show (313 : ℕ) = 311 + 2 by norm_num, Nat.count_add, c63]; decide
  have c65 : Nat.count Nat.Prime 317 = 65 := by
    rw [show (317 : ℕ) = 313 + 4 by norm_num, Nat.count_add, c64]; decide
  have c66 : Nat.count Nat.Prime 331 = 66 := by
    rw [show (331 : ℕ) = 317 + 14 by norm_num, Nat.count_add, c65]; decide
  have c67 : Nat.count Nat.Prime 337 = 67 := by
    rw [show (337 : ℕ) = 331 + 6 by norm_num, Nat.count_add, c66]; decide
  have c68 : Nat.count Nat.Prime 347 = 68 := by
    rw [show (347 : ℕ) = 337 + 10 by norm_num, Nat.count_add, c67]; decide
  have c69 : Nat.count Nat.Prime 349 = 69 := by
    rw [show (349 : ℕ) = 347 + 2 by norm_num, Nat.count_add, c68]; decide
  have c70 : Nat.count Nat.Prime 353 = 70 := by
    rw [show (353 : ℕ) = 349 + 4 by norm_num, Nat.count_add, c69]; decide
  have c71 : Nat.count Nat.Prime 359 = 71 := by
    rw [show (359 : ℕ) = 353 + 6 by norm_num, Nat.count_add, c70]; decide
  have c72 : Nat.count Nat.Prime 367 = 72 := by
    rw [show (367 : ℕ) = 359 + 8 by norm_num, Nat.count_add, c71]; decide
  have c73 : Nat.count Nat.Prime 373 = 73 := by
    rw [show (373 : ℕ) = 367 + 6 by norm_num, Nat.count_add, c72]; decide
  have c74 : Nat.count Nat.Prime 379 = 74 := by
    rw [show (379 : ℕ) = 373 + 6 by norm_num, Nat.count_add, c73]; decide
  have c75 : Nat.count Nat.Prime 383 = 75 := by
    rw [show (383 : ℕ) = 379 + 4 by norm_num, Nat.count_add, c74]; decide
  have c76 : Nat.count Nat.Prime 389 = 76 := by
    rw [show (389 : ℕ) = 383 + 6 by norm_num, Nat.count_add, c75]; decide
  have c77 : Nat.count Nat.Prime 397 = 77 := by
    rw [show (397 : ℕ) = 389 + 8 by norm_num, Nat.count_add, c76]; decide
  have c78 : Nat.count Nat.Prime 401 = 78 := by
    rw [show (401 : ℕ) = 397 + 4 by norm_num, Nat.count_add, c77]; decide
  have c79 : Nat.count Nat.Prime 409 = 79 := by
    rw [show (409 : ℕ) = 401 + 8 by norm_num, Nat.count_add, c78]; decide
  have c80 : Nat.count Nat.Prime 419 = 80 := by
    rw [show (419 : ℕ) = 409 + 10 by norm_num, Nat.count_add, c79]; decide
  have c81 : Nat.count Nat.Prime 421 = 81 := by
    rw [show (421 : ℕ) = 419 + 2 by norm_num, Nat.count_add, c80]; decide
  have c82 : Nat.count Nat.Prime 431 = 82 := by
    rw [show (431 : ℕ) = 421 + 10 by norm_num, Nat.count_add, c81]; decide
  have c83 : Nat.count Nat.Prime 433 = 83 := by
    rw [show (433 : ℕ) = 431 + 2 by norm_num, Nat.count_add, c82]; decide
  have c84 : Nat.count Nat.Prime 439 = 84 := by
    rw [show (439 : ℕ) = 433 + 6 by norm_num, Nat.count_add, c83]; decide
  have c85 : Nat.count Nat.Prime 443 = 85 := by
    rw [show (443 : ℕ) = 439 + 4 by norm_num, Nat.count_add, c84]; decide
  have c86 : Nat.count Nat.Prime 449 = 86 := by
    rw [show (449 : ℕ) = 443 + 6 by norm_num, Nat.count_add, c85]; decide
  have c87 : Nat.count Nat.Prime 457 = 87 := by
    rw [show (457 : ℕ) = 449 + 8 by norm_num, Nat.count_add, c86]; decide
  have n0 : Nat.nth Nat.Prime 0 = 2 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 2) (by norm_num); rwa [c0] at h
  have n1 : Nat.nth Nat.Prime 1 = 3 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 3) (by norm_num); rwa [c1] at h
  have n2 : Nat.nth Nat.Prime 2 = 5 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num); rwa [c2] at h
  have n3 : Nat.nth Nat.Prime 3 = 7 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 7) (by norm_num); rwa [c3] at h
  have n4 : Nat.nth Nat.Prime 4 = 11 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 11) (by norm_num); rwa [c4] at h
  have n5 : Nat.nth Nat.Prime 5 = 13 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 13) (by norm_num); rwa [c5] at h
  have n6 : Nat.nth Nat.Prime 6 = 17 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 17) (by norm_num); rwa [c6] at h
  have n7 : Nat.nth Nat.Prime 7 = 19 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 19) (by norm_num); rwa [c7] at h
  have n8 : Nat.nth Nat.Prime 8 = 23 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 23) (by norm_num); rwa [c8] at h
  have n9 : Nat.nth Nat.Prime 9 = 29 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 29) (by norm_num); rwa [c9] at h
  have n10 : Nat.nth Nat.Prime 10 = 31 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 31) (by norm_num); rwa [c10] at h
  have n11 : Nat.nth Nat.Prime 11 = 37 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 37) (by norm_num); rwa [c11] at h
  have n12 : Nat.nth Nat.Prime 12 = 41 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 41) (by norm_num); rwa [c12] at h
  have n13 : Nat.nth Nat.Prime 13 = 43 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 43) (by norm_num); rwa [c13] at h
  have n14 : Nat.nth Nat.Prime 14 = 47 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 47) (by norm_num); rwa [c14] at h
  have n15 : Nat.nth Nat.Prime 15 = 53 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 53) (by norm_num); rwa [c15] at h
  have n16 : Nat.nth Nat.Prime 16 = 59 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 59) (by norm_num); rwa [c16] at h
  have n17 : Nat.nth Nat.Prime 17 = 61 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 61) (by norm_num); rwa [c17] at h
  have n18 : Nat.nth Nat.Prime 18 = 67 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 67) (by norm_num); rwa [c18] at h
  have n19 : Nat.nth Nat.Prime 19 = 71 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 71) (by norm_num); rwa [c19] at h
  have n20 : Nat.nth Nat.Prime 20 = 73 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 73) (by norm_num); rwa [c20] at h
  have n21 : Nat.nth Nat.Prime 21 = 79 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 79) (by norm_num); rwa [c21] at h
  have n22 : Nat.nth Nat.Prime 22 = 83 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 83) (by norm_num); rwa [c22] at h
  have n23 : Nat.nth Nat.Prime 23 = 89 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 89) (by norm_num); rwa [c23] at h
  have n24 : Nat.nth Nat.Prime 24 = 97 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 97) (by norm_num); rwa [c24] at h
  have n25 : Nat.nth Nat.Prime 25 = 101 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 101) (by norm_num); rwa [c25] at h
  have n26 : Nat.nth Nat.Prime 26 = 103 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 103) (by norm_num); rwa [c26] at h
  have n27 : Nat.nth Nat.Prime 27 = 107 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 107) (by norm_num); rwa [c27] at h
  have n28 : Nat.nth Nat.Prime 28 = 109 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 109) (by norm_num); rwa [c28] at h
  have n29 : Nat.nth Nat.Prime 29 = 113 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 113) (by norm_num); rwa [c29] at h
  have n30 : Nat.nth Nat.Prime 30 = 127 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 127) (by norm_num); rwa [c30] at h
  have n31 : Nat.nth Nat.Prime 31 = 131 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 131) (by norm_num); rwa [c31] at h
  have n32 : Nat.nth Nat.Prime 32 = 137 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 137) (by norm_num); rwa [c32] at h
  have n33 : Nat.nth Nat.Prime 33 = 139 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 139) (by norm_num); rwa [c33] at h
  have n34 : Nat.nth Nat.Prime 34 = 149 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 149) (by norm_num); rwa [c34] at h
  have n35 : Nat.nth Nat.Prime 35 = 151 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 151) (by norm_num); rwa [c35] at h
  have n36 : Nat.nth Nat.Prime 36 = 157 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 157) (by norm_num); rwa [c36] at h
  have n37 : Nat.nth Nat.Prime 37 = 163 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 163) (by norm_num); rwa [c37] at h
  have n38 : Nat.nth Nat.Prime 38 = 167 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 167) (by norm_num); rwa [c38] at h
  have n39 : Nat.nth Nat.Prime 39 = 173 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 173) (by norm_num); rwa [c39] at h
  have n40 : Nat.nth Nat.Prime 40 = 179 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 179) (by norm_num); rwa [c40] at h
  have n41 : Nat.nth Nat.Prime 41 = 181 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 181) (by norm_num); rwa [c41] at h
  have n42 : Nat.nth Nat.Prime 42 = 191 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 191) (by norm_num); rwa [c42] at h
  have n43 : Nat.nth Nat.Prime 43 = 193 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 193) (by norm_num); rwa [c43] at h
  have n44 : Nat.nth Nat.Prime 44 = 197 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 197) (by norm_num); rwa [c44] at h
  have n45 : Nat.nth Nat.Prime 45 = 199 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 199) (by norm_num); rwa [c45] at h
  have n46 : Nat.nth Nat.Prime 46 = 211 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 211) (by norm_num); rwa [c46] at h
  have n47 : Nat.nth Nat.Prime 47 = 223 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 223) (by norm_num); rwa [c47] at h
  have n48 : Nat.nth Nat.Prime 48 = 227 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 227) (by norm_num); rwa [c48] at h
  have n49 : Nat.nth Nat.Prime 49 = 229 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 229) (by norm_num); rwa [c49] at h
  have n50 : Nat.nth Nat.Prime 50 = 233 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 233) (by norm_num); rwa [c50] at h
  have n51 : Nat.nth Nat.Prime 51 = 239 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 239) (by norm_num); rwa [c51] at h
  have n52 : Nat.nth Nat.Prime 52 = 241 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 241) (by norm_num); rwa [c52] at h
  have n53 : Nat.nth Nat.Prime 53 = 251 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 251) (by norm_num); rwa [c53] at h
  have n54 : Nat.nth Nat.Prime 54 = 257 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 257) (by norm_num); rwa [c54] at h
  have n55 : Nat.nth Nat.Prime 55 = 263 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 263) (by norm_num); rwa [c55] at h
  have n56 : Nat.nth Nat.Prime 56 = 269 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 269) (by norm_num); rwa [c56] at h
  have n57 : Nat.nth Nat.Prime 57 = 271 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 271) (by norm_num); rwa [c57] at h
  have n58 : Nat.nth Nat.Prime 58 = 277 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 277) (by norm_num); rwa [c58] at h
  have n59 : Nat.nth Nat.Prime 59 = 281 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 281) (by norm_num); rwa [c59] at h
  have n60 : Nat.nth Nat.Prime 60 = 283 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 283) (by norm_num); rwa [c60] at h
  have n61 : Nat.nth Nat.Prime 61 = 293 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 293) (by norm_num); rwa [c61] at h
  have n62 : Nat.nth Nat.Prime 62 = 307 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 307) (by norm_num); rwa [c62] at h
  have n63 : Nat.nth Nat.Prime 63 = 311 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 311) (by norm_num); rwa [c63] at h
  have n64 : Nat.nth Nat.Prime 64 = 313 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 313) (by norm_num); rwa [c64] at h
  have n65 : Nat.nth Nat.Prime 65 = 317 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 317) (by norm_num); rwa [c65] at h
  have n66 : Nat.nth Nat.Prime 66 = 331 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 331) (by norm_num); rwa [c66] at h
  have n67 : Nat.nth Nat.Prime 67 = 337 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 337) (by norm_num); rwa [c67] at h
  have n68 : Nat.nth Nat.Prime 68 = 347 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 347) (by norm_num); rwa [c68] at h
  have n69 : Nat.nth Nat.Prime 69 = 349 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 349) (by norm_num); rwa [c69] at h
  have n70 : Nat.nth Nat.Prime 70 = 353 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 353) (by norm_num); rwa [c70] at h
  have n71 : Nat.nth Nat.Prime 71 = 359 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 359) (by norm_num); rwa [c71] at h
  have n72 : Nat.nth Nat.Prime 72 = 367 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 367) (by norm_num); rwa [c72] at h
  have n73 : Nat.nth Nat.Prime 73 = 373 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 373) (by norm_num); rwa [c73] at h
  have n74 : Nat.nth Nat.Prime 74 = 379 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 379) (by norm_num); rwa [c74] at h
  have n75 : Nat.nth Nat.Prime 75 = 383 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 383) (by norm_num); rwa [c75] at h
  have n76 : Nat.nth Nat.Prime 76 = 389 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 389) (by norm_num); rwa [c76] at h
  have n77 : Nat.nth Nat.Prime 77 = 397 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 397) (by norm_num); rwa [c77] at h
  have n78 : Nat.nth Nat.Prime 78 = 401 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 401) (by norm_num); rwa [c78] at h
  have n79 : Nat.nth Nat.Prime 79 = 409 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 409) (by norm_num); rwa [c79] at h
  have n80 : Nat.nth Nat.Prime 80 = 419 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 419) (by norm_num); rwa [c80] at h
  have n81 : Nat.nth Nat.Prime 81 = 421 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 421) (by norm_num); rwa [c81] at h
  have n82 : Nat.nth Nat.Prime 82 = 431 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 431) (by norm_num); rwa [c82] at h
  have n83 : Nat.nth Nat.Prime 83 = 433 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 433) (by norm_num); rwa [c83] at h
  have n84 : Nat.nth Nat.Prime 84 = 439 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 439) (by norm_num); rwa [c84] at h
  have n85 : Nat.nth Nat.Prime 85 = 443 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 443) (by norm_num); rwa [c85] at h
  have n86 : Nat.nth Nat.Prime 86 = 449 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 449) (by norm_num); rwa [c86] at h
  have n87 : Nat.nth Nat.Prime 87 = 457 := by
    have h := Nat.nth_count (p := Nat.Prime) (n := 457) (by norm_num); rwa [c87] at h
  have hF : ∀ j, j < 88 → Nat.nth Nat.Prime j = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457] : List ℕ).getD j 0 := by
    intro j hj
    interval_cases j
    · exact n0
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n5
    · exact n6
    · exact n7
    · exact n8
    · exact n9
    · exact n10
    · exact n11
    · exact n12
    · exact n13
    · exact n14
    · exact n15
    · exact n16
    · exact n17
    · exact n18
    · exact n19
    · exact n20
    · exact n21
    · exact n22
    · exact n23
    · exact n24
    · exact n25
    · exact n26
    · exact n27
    · exact n28
    · exact n29
    · exact n30
    · exact n31
    · exact n32
    · exact n33
    · exact n34
    · exact n35
    · exact n36
    · exact n37
    · exact n38
    · exact n39
    · exact n40
    · exact n41
    · exact n42
    · exact n43
    · exact n44
    · exact n45
    · exact n46
    · exact n47
    · exact n48
    · exact n49
    · exact n50
    · exact n51
    · exact n52
    · exact n53
    · exact n54
    · exact n55
    · exact n56
    · exact n57
    · exact n58
    · exact n59
    · exact n60
    · exact n61
    · exact n62
    · exact n63
    · exact n64
    · exact n65
    · exact n66
    · exact n67
    · exact n68
    · exact n69
    · exact n70
    · exact n71
    · exact n72
    · exact n73
    · exact n74
    · exact n75
    · exact n76
    · exact n77
    · exact n78
    · exact n79
    · exact n80
    · exact n81
    · exact n82
    · exact n83
    · exact n84
    · exact n85
    · exact n86
    · exact n87
  have hp : ∀ m, 1 ≤ m → m ≤ 88 → prime m = ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457] : List ℕ).getD (m - 1) 0 :=
    fun m h1 h2 => hF (m - 1) (by omega)
  have hs : ∀ m k, 1 ≤ m → m + k ≤ 88 → ∑ i ∈ Finset.Icc 1 k, prime (m + i) =
      ∑ i ∈ Finset.Icc 1 k, ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457] : List ℕ).getD (m + i - 1) 0 := by
    intro m k h1 h2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    exact hp (m + i) (by omega) (by omega)
  intro n h1 h20
  interval_cases n
  · refine ⟨2, by norm_num, ?_⟩
    rw [hs 1 2 (by norm_num) (by norm_num), hp 1 (by norm_num) (by norm_num)]
    decide
  · refine ⟨2, by norm_num, ?_⟩
    rw [hs 2 2 (by norm_num) (by norm_num), hp 2 (by norm_num) (by norm_num)]
    decide
  · refine ⟨6, by norm_num, ?_⟩
    rw [hs 3 6 (by norm_num) (by norm_num), hp 3 (by norm_num) (by norm_num)]
    decide
  · refine ⟨6, by norm_num, ?_⟩
    rw [hs 4 6 (by norm_num) (by norm_num), hp 4 (by norm_num) (by norm_num)]
    decide
  · refine ⟨6, by norm_num, ?_⟩
    rw [hs 5 6 (by norm_num) (by norm_num), hp 5 (by norm_num) (by norm_num)]
    decide
  · refine ⟨6, by norm_num, ?_⟩
    rw [hs 6 6 (by norm_num) (by norm_num), hp 6 (by norm_num) (by norm_num)]
    decide
  · refine ⟨4, by norm_num, ?_⟩
    rw [hs 7 4 (by norm_num) (by norm_num), hp 7 (by norm_num) (by norm_num)]
    decide
  · refine ⟨8, by norm_num, ?_⟩
    rw [hs 8 8 (by norm_num) (by norm_num), hp 8 (by norm_num) (by norm_num)]
    decide
  · refine ⟨4, by norm_num, ?_⟩
    rw [hs 9 4 (by norm_num) (by norm_num), hp 9 (by norm_num) (by norm_num)]
    decide
  · refine ⟨30, by norm_num, ?_⟩
    rw [hs 10 30 (by norm_num) (by norm_num), hp 10 (by norm_num) (by norm_num)]
    decide
  · refine ⟨7, by norm_num, ?_⟩
    rw [hs 11 7 (by norm_num) (by norm_num), hp 11 (by norm_num) (by norm_num)]
    decide
  · refine ⟨31, by norm_num, ?_⟩
    rw [hs 12 31 (by norm_num) (by norm_num), hp 12 (by norm_num) (by norm_num)]
    decide
  · refine ⟨37, by norm_num, ?_⟩
    rw [hs 13 37 (by norm_num) (by norm_num), hp 13 (by norm_num) (by norm_num)]
    decide
  · refine ⟨67, by norm_num, ?_⟩
    rw [hs 14 67 (by norm_num) (by norm_num), hp 14 (by norm_num) (by norm_num)]
    decide
  · refine ⟨22, by norm_num, ?_⟩
    rw [hs 15 22 (by norm_num) (by norm_num), hp 15 (by norm_num) (by norm_num)]
    decide
  · refine ⟨60, by norm_num, ?_⟩
    rw [hs 16 60 (by norm_num) (by norm_num), hp 16 (by norm_num) (by norm_num)]
    decide
  · refine ⟨46, by norm_num, ?_⟩
    rw [hs 17 46 (by norm_num) (by norm_num), hp 17 (by norm_num) (by norm_num)]
    decide
  · refine ⟨38, by norm_num, ?_⟩
    rw [hs 18 38 (by norm_num) (by norm_num), hp 18 (by norm_num) (by norm_num)]
    decide
  · refine ⟨69, by norm_num, ?_⟩
    rw [hs 19 69 (by norm_num) (by norm_num), hp 19 (by norm_num) (by norm_num)]
    decide
  · refine ⟨13, by norm_num, ?_⟩
    rw [hs 20 13 (by norm_num) (by norm_num), hp 20 (by norm_num) (by norm_num)]
    decide
