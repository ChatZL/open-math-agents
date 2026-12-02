import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H3.R2
-- Credit: @ChatZL
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R2.H2 := by
  intro p e hp hp2 h3 ho
  obtain ⟨m, rfl⟩ := ho
  have : p ^ (2 * m + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    have : p ^ 2 % 4 = 1 := by simp [Nat.pow_mod, h3]
    simp [this, h3]
  have hd : 2 ^ 2 ∣ 1 + p ^ (2 * m + 1) := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd

