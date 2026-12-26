import OMAReductions.R_oeis_a240827_R1_H3_R1

-- Credit: @damred

namespace PrefixCertificate

-- The i-th ten-bit field stores the candidate value at i.
-- Lean checks the initial values, every recurrence and the tail bound.
private def table (i : Nat) : Nat :=
  ((0x745ce6d9cd75dd1771c574dcb799c4701b0725d76d9ce691d16f9cc721b273d98775d1721c1699ce655b96f1ce70dcb71dc16e59a7097772dae775b96b9c56cdd6661b56a1bc7059e691b36d9c565dcb685d0655836c5a5721826b1ad731986c1a86b198679a66f19e619bc6edab6618f63d956558763dac72dc56818460d93689ad62da66559f601b6661955a18b665956698d685876499e679ba68592605415f1806d9a86b5ad5f5755c55c5e1686c99566da5635bf5415d571bd63183599a26618858d6e6119860d6c5e56b605565dd816416257d7e5c5945b98f5ad6b54d5c6358c6355a619575a1685ed89595625f96e5993f5296f6319e5f9575595f5d5685a1535ad885b16e4f96f559465296861d6f50555559505456c5656251d56529485296a5b98656d594ed3e4fd3e5ad545893e57d4451149541795196848d5151d405c52c5992451d3d579564e1564e152489565a9404f923561444bd2b4e153501625215c511314814d51d444bd404a8f64c9365d1315413e4a91545d4b5414a4814a5592646cfc4990e4b14b5e1594cd0e4811048cd84bd4b6013046d203e50e481194f1205293048101415203e50f4815d49d1a4351d481144491a475214691e4891746914451104951a475024511044d144292e4451a3d90e449054510c4910542d054210c3e90e41518409064290542cfc420fd411054190f3e4ff3fd083f0f73f104424fc3ecf53fcfc3d8f63fcff3fcf23f0ea3ecf23e4f63dcf93b4f03a8f83bcf03b0f43c0f33a8e73a4f43d8f63b4e13bce03b4d23b4f03c0eb390ec3a4ed38cef39cdb36cdb358d1384e93c4e7394d433ce436cd5324c93c0e7370c3374e639cd4334d5348c22dcd13bcf0344cb360c72fcd8370e5354ca300bd310c336cc7370bd334c7300c730ccc318c0354d1310ab2d4c03a8c0310b7334ba2b8b42e0d8314c12b8b62d8ba2ecba330bc2c8ba2f4c1294ae2a0c6308cd2e8bd28c9c2a49e2d0ae2f8b42c8a527cad264b4250b42b8b12a4a22989f270a8304b424c91258ad288a22acaf2889e25090240902a09f284a2294b7270942107b23ca13008e26c90288922409d25c9020c8d2409420890258972408a2708a2587e2348e21c8d2149421c8a220842188622886204812088620484214841f87b2048320c7b1f87d1e07d1e87e1e07c1d47e1d4781e8781d46e1dc781cc751c87e1b86f1c47e1e06317c751e86d18c711e06919c661c86c1905d1a86418c6018c781b4601806d19060160611805c170601a4651685a158601205d150671805a18061168481244e150541505d1845a1304912c4b12c48158561804b1284814c4c1204513848158521203f0fc48110481144f1104510044108420f43f10841108411103c0e4380e43c0e43f0fc3e0f0330f0330ec310cc350cc3c0d0390c0350b0300a82f0c0350c0300b0310a8280942a09c2d0c03209c240802109024098240902b0902406c21080240842106c1e0701e06c1d0741e0701d0601805018058170601a064120400e04812048120481203c0e0340f03c0f0300b028090200702409024060140400c0200400 : Nat) >>> (10 * i)) % 1024

private def test (i : Nat) : Bool :=
  decide (0 < table i ∧ (100 ≤ i → table i ≤ i) ∧
    (i ≤ 6 → table i = i) ∧
    (7 ≤ i → table i =
      table (i - table (i - 3)) + table (i - table (i - 6))))

private def check : Nat → Bool
  | 0 => true
  | m + 1 => test (m + 1) && check m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem verified : check 901 = true := by decide +kernel

private theorem tested (n : Nat) (h : check n = true) :
    ∀ i, 1 ≤ i → i ≤ n → test i = true := by
  induction n with
  | zero => intro i hi hn; omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    intro i hi hn
    by_cases he : i = n + 1
    · exact he.symm ▸ h.1
    · exact ih h.2 i hi (by omega)

theorem bound (f : Nat → Nat) (N : Nat) (hN : N ≤ 901)
    (base : ∀ i, 1 ≤ i → i ≤ 6 → f i = i)
    (step : ∀ m, 7 ≤ m → m ≤ N →
      f (m - 3) < m ∧ f (m - 6) < m ∧
      f m = f (m - f (m - 3)) + f (m - f (m - 6))) :
    ∀ i, 100 ≤ i → i ≤ N → f i ≤ i := by
  have info (i : Nat) (lo : 1 ≤ i) (hi : i ≤ N) :
      0 < table i ∧ (100 ≤ i → table i ≤ i) ∧
      (i ≤ 6 → table i = i) ∧
      (7 ≤ i → table i =
        table (i - table (i - 3)) + table (i - table (i - 6))) := by
    have h := tested 901 verified i lo (Nat.le_trans hi hN)
    unfold test at h
    exact of_decide_eq_true h
  have agree (i : Nat) (lo : 1 ≤ i) (hi : i ≤ N) : f i = table i := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have row := info i lo hi
      by_cases small : i ≤ 6
      · exact (base i lo small).trans (row.2.2.1 small).symm
      have start : 7 ≤ i := by omega
      obtain ⟨hl, hr, rule⟩ := step i start hi
      have left := ih (i - 3) (by omega) (by omega) (by omega)
      have right := ih (i - 6) (by omega) (by omega) (by omega)
      have pl := (info (i - 3) (by omega) (by omega)).1
      have pr := (info (i - 6) (by omega) (by omega)).1
      have u := ih (i - f (i - 3)) (by omega) (by omega) (by omega)
      have v := ih (i - f (i - 6)) (by omega) (by omega) (by omega)
      rw [rule, u, v, left, right]
      exact (row.2.2.2 start).symm
  intro i lo hi
  rw [agree i (by omega) hi]
  exact (info i (by omega) hi).2.1 lo

end PrefixCertificate

theorem OMA.solution : OMA.R_oeis_a240827_R1_H3_R1.H1 := by
  intro k hk f hlow base step
  have b := PrefixCertificate.bound f (3 * k + 1) (by omega) base step
  have h₁ := b (3 * k - 1) (by omega) (by omega)
  have h₂ := b (3 * k - 4) (by omega) (by omega)
  constructor <;> omega
