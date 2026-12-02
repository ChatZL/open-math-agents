import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R3.H2.R3
-- Credit: @ChatZL
-- H1 := ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →     (1 + p ^ e).factorization 2 = 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3.H1 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpe : p ^ e % 4 = 1 := by
    rcases he with ⟨m, rfl⟩ | h1
    · rw [← two_mul, pow_mul, Nat.pow_mod]
      have : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      simp [this]
    · rw [Nat.pow_mod, h1]; simp
  have h2 : 2 ∣ 1 + p ^ e := by omega
  obtain ⟨k, hk⟩ := h2
  have hk2 : ¬ 2 ∣ k := by omega
  rw [hk, Nat.factorization_mul (by norm_num) (by omega)]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hk2]

