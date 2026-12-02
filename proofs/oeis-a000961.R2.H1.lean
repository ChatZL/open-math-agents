import OMAReductions.R_oeis_a000961_R2

/-!
Step oeis-a000961.R2.H1: for a finite set `S` of odd primes with product `D`,
`J(-∑_p ∏_{q ≠ p} q | D) = (-1)^C(t+1,2)`, where `t` counts the primes `≡ 3 (mod 4)`.

Induction on `S`. Inserting a new prime `p` turns the deletion sum `σ` into `D + p σ`
(`deletion_sum_insert` from the reduction), so modulo `p` the new numerator is `-D` and
modulo `D` it is `-p σ`. Hence the new symbol is `χ₄(p) J(D|p) J(p|D)` times the old one,
and quadratic reciprocity together with `D ≡ (-1)^t (mod 4)` gives the sign.
-/

namespace OMA.A000961R2H1

open Finset ZMod

lemma prod_mod_four (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ Odd p) :
    (∏ p ∈ S, p) % 4 = if Even (S.filter fun p => p % 4 = 3).card then 1 else 3 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hS : ∀ q ∈ S, q.Prime ∧ Odd q := fun q hq => h q (mem_insert_of_mem hq)
    have hpo : p % 4 = 1 ∨ p % 4 = 3 := by
      obtain ⟨k, hk⟩ := (h p (mem_insert_self p S)).2; omega
    have hpf : p ∉ S.filter fun q => q % 4 = 3 := fun hm => hp (mem_filter.mp hm).1
    rw [prod_insert hp, Nat.mul_mod, ih hS, filter_insert]
    rcases hpo with h1 | h3
    · have : ¬ p % 4 = 3 := by omega
      simp only [if_neg this, h1]
      by_cases he : Even (S.filter fun q => q % 4 = 3).card <;> simp [he]
    · simp only [if_pos h3, h3]
      by_cases he : Even (S.filter fun q => q % 4 = 3).card <;>
        simp [he, Nat.even_add_one, card_insert_eq_ite, mem_filter, hp]

lemma choose_step (t : ℕ) :
    (-1 : ℤ) ^ (t + 1 + 1).choose 2 = (-1 : ℤ) ^ (t + 1).choose 2 * (-1) ^ (t + 1) := by
  rw [← pow_add]
  congr 1
  rw [Nat.choose_succ_succ, Nat.choose_one_right]
  ring

theorem main_ind (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ Odd p) :
    jacobiSym (-(∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℤ))) (∏ p ∈ S, p) =
      (-1 : ℤ) ^ ((S.filter fun p => p % 4 = 3).card + 1).choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hS : ∀ q ∈ S, q.Prime ∧ Odd q := fun q hq => h q (mem_insert_of_mem hq)
    obtain ⟨hpp, hpodd⟩ := h p (mem_insert_self p S)
    have hpf : p ∉ S.filter fun q => q % 4 = 3 := fun hm => hp (mem_filter.mp hm).1
    have hD4 := prod_mod_four S hS
    set D := ∏ q ∈ S, q with hD
    set σ := ∑ r ∈ S, ∏ a ∈ S.erase r, (a : ℤ) with hσ
    set t := (S.filter fun q => q % 4 = 3).card with ht
    have hDpos : 0 < D := prod_pos fun q hq => (hS q hq).1.pos
    have hDodd : Odd D := Nat.odd_iff.mpr (by split_ifs at hD4 <;> omega)
    have hcop : Nat.Coprime p D := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hpp (hS q hq).1).mpr (fun e => hp (e ▸ hq))
    have hgcd : (p : ℤ).gcd (D : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop
    have hsq : jacobiSym p D * jacobiSym p D = 1 := by
      rw [← pow_two]; exact jacobiSym.sq_one hgcd
    have : NeZero p := ⟨hpp.ne_zero⟩
    have : NeZero D := ⟨hDpos.ne'⟩
    have hcast : (∏ a ∈ S, (a : ℤ)) = (D : ℤ) := by rw [hD]; push_cast; rfl
    have hsum := OMA.R_oeis_a000961_R2.deletion_sum_insert S p hp
    rw [hcast] at hsum
    rw [hsum, prod_insert hp]
    have e1 : jacobiSym (-((D : ℤ) + p * σ)) p = χ₄ p * jacobiSym D p := by
      rw [← jacobiSym.neg _ hpodd]
      apply jacobiSym.mod_left'
      rw [show -((D : ℤ) + p * σ) = -(D : ℤ) + (p : ℤ) * (-σ) by ring,
        Int.add_mul_emod_self_left]
    have e2 : jacobiSym (-((D : ℤ) + p * σ)) D = jacobiSym p D * jacobiSym (-σ) D := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      rw [show -((D : ℤ) + p * σ) = (p : ℤ) * (-σ) + (D : ℤ) * (-1) by ring,
        Int.add_mul_emod_self_left]
    rw [jacobiSym.mul_right, e1, e2, ih hS, filter_insert]
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by obtain ⟨k, hk⟩ := hpodd; omega) with h1 | h3
    · have hn : ¬ p % 4 = 3 := by omega
      rw [if_neg hn, χ₄_nat_one_mod_four h1,
        ← jacobiSym.quadratic_reciprocity_one_mod_four h1 hDodd]
      linear_combination (-1 : ℤ) ^ (t + 1).choose 2 * hsq
    · rw [if_pos h3, card_insert_of_notMem hpf, χ₄_nat_three_mod_four h3, choose_step]
      by_cases he : Even t
      · rw [if_pos he] at hD4
        rw [jacobiSym.quadratic_reciprocity_one_mod_four hD4 hpodd,
          (Even.add_one he).neg_one_pow]
        linear_combination -((-1 : ℤ) ^ (t + 1).choose 2) * hsq
      · rw [if_neg he] at hD4
        have hr := jacobiSym.quadratic_reciprocity_three_mod_four h3 hD4
        have ho : Even (t + 1) := Nat.even_add_one.mpr he
        rw [ho.neg_one_pow]
        rw [show jacobiSym (D : ℤ) p = -jacobiSym p D by rw [hr]; ring]
        linear_combination (-1 : ℤ) ^ (t + 1).choose 2 * hsq

end OMA.A000961R2H1

theorem OMA.solution : OMA.R_oeis_a000961_R2.H1 := by
  intro S hS
  exact OMA.A000961R2H1.main_ind S hS
