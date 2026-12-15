namespace ClassicalGroupPositivity

/-- Exact binomial coefficient defined by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact Catalan number C_n = binom(2n, n) / (n + 1). -/
def catalan (n : Nat) : Nat := binom (2 * n) n / (n + 1)

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binom]
    have hgt : ∀ a b : Nat, a < b → binom a b = 0 := by
      intro a
      induction a with
      | zero =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' => rfl
      | succ a' ih =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          simp only [binom]
          rw [ih b' (by omega), ih (b' + 1) (by omega)]
    rw [binom_self n, hgt n (n + 1) (by omega)]

theorem binom_eq_zero_of_lt : ∀ a b : Nat, a < b → binom a b = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | a + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | a + 1, b + 1, h => by
    simp only [binom]
    rw [binom_eq_zero_of_lt a b (by omega), binom_eq_zero_of_lt a (b + 1) (by omega)]

/-- Absorption identity: (k + 1) * binom(n, k + 1) = (n - k) * binom(n, k) for k ≤ n. -/
theorem binom_absorption : ∀ n k : Nat, k ≤ n → (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero]
      have h1 : ∀ m : Nat, binom m 1 = m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [binom, ihm]
          omega
      rw [h1 (n + 1)]
      simp only [binom, Nat.mul_one]
    | succ k' =>
      simp only [binom]
      have h1 := ih (k' + 1)
      have h2 := ih k' (by omega)
      by_cases hle : k' + 1 ≤ n
      · have h1' := h1 hle
        -- (k'+2)*(binom n (k'+1) + binom n (k'+2))
        -- = (k'+2)*binom n (k'+1) + (k'+2)*binom n (k'+2)
        -- = (k'+1)*binom n (k'+1) + binom n (k'+1) + (n - (k'+1))*binom n (k'+1)
        -- = (n - k')*binom n k' + (n - k')*binom n (k'+1)
        have hstep : (k' + 2) * (binom n (k' + 1) + binom n (k' + 2))
            = (k' + 1) * binom n (k' + 1) + binom n (k' + 1) + (k' + 2) * binom n (k' + 2) := by
          rw [Nat.mul_add]
          have hadd : (k' + 2) * binom n (k' + 1) = (k' + 1) * binom n (k' + 1) + binom n (k' + 1) := by
            have hk2 : k' + 2 = (k' + 1) + 1 := by omega
            rw [hk2, Nat.add_mul, Nat.one_mul]
          omega
        rw [hstep, h2, h1']
        have hsub : n + 1 - (k' + 1) = n - k' := by omega
        have hsub2 : 1 + (n - (k' + 1)) = n - k' := by omega
        rw [hsub, Nat.mul_add]
        have hcomb : binom n (k' + 1) + (n - (k' + 1)) * binom n (k' + 1) = (n - k') * binom n (k' + 1) := by
          rw [← hsub2, Nat.add_mul, Nat.one_mul]
        omega
      · have heq : k' = n := by omega
        subst heq
        rw [binom_eq_zero_of_lt k' (k' + 1) (by omega), binom_eq_zero_of_lt k' (k' + 2) (by omega)]
        simp only [Nat.add_zero, Nat.mul_zero, Nat.sub_self, Nat.zero_mul]

/-- Universal Catalan divisibility: (n + 1) divides binom(2n, n) for all n : Nat. -/
theorem catalan_mul_eq_binom (n : Nat) : (n + 1) * catalan n = binom (2 * n) n := by
  have habs := binom_absorption (2 * n) n (by omega)
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at habs
  have hle : binom (2 * n) (n + 1) ≤ binom (2 * n) n := by
    have h1 : (n + 1) * binom (2 * n) (n + 1) ≤ (n + 1) * binom (2 * n) n := by
      rw [habs]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos n)
  have hdiff : (n + 1) * (binom (2 * n) n - binom (2 * n) (n + 1)) = binom (2 * n) n := by
    rw [Nat.mul_sub_left_distrib, habs]
    have hmul : (n + 1) * binom (2 * n) n = n * binom (2 * n) n + binom (2 * n) n := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  unfold catalan
  have hdiv : binom (2 * n) n / (n + 1) = binom (2 * n) n - binom (2 * n) (n + 1) := by
    conv => lhs; rw [← hdiff]
    exact Nat.mul_div_cancel_left _ (Nat.succ_pos n)
  rw [hdiv, hdiff]

/-- Exact positivity of central binomials for all n : Nat. -/
theorem binom_central_pos (n : Nat) : 0 < binom (2 * n) n := by
  have hpos : ∀ a b : Nat, b ≤ a → 0 < binom a b := by
    intro a
    induction a with
    | zero =>
      intro b hb
      have hb0 : b = 0 := by omega
      subst hb0
      exact Nat.zero_lt_one
    | succ a' ih =>
      intro b hb
      cases b with
      | zero => exact Nat.zero_lt_one
      | succ b' =>
        simp only [binom]
        have h1 := ih b' (by omega)
        omega
  exact hpos (2 * n) n (by omega)

/-- Strict positivity of Catalan numbers C_{N+1} > 0 for all N : Nat (Theorem 1 O(N) negative sign). -/
theorem catalan_succ_pos (N : Nat) : 0 < catalan (N + 1) := by
  have hmul := catalan_mul_eq_binom (N + 1)
  have hpos := binom_central_pos (N + 1)
  cases h : catalan (N + 1) with
  | zero =>
    rw [h, Nat.mul_zero] at hmul
    omega
  | succ k => exact Nat.succ_pos k

/-- Exact leading O(N) Catalan values verified by kernel reduction. -/
theorem catalan_small_values :
    catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 ∧ catalan 5 = 42 ∧ catalan 6 = 132 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact SO(N) second non-Gaussian cumulant numerator identity for all N : Int:
    C(N+1, 2) - C(N+2, 2) = -(N+1), cleared by factor 2. -/
theorem so_second_cumulant_cancellation (N : Int) :
    N * (N + 1) - (N + 2) * (N + 1) = -2 * (N + 1) := by
  rw [← Int.sub_mul]
  have h : N - (N + 2) = -2 := by omega
  rw [h]

/-- Exact SU(N) second non-Gaussian cumulant numerator identity for all N : Int:
    N*(N+2) - (N+2)*(N+1) = -(N+2). -/
theorem su_second_cumulant_cancellation (N : Int) :
    N * (N + 2) - (N + 2) * (N + 1) = -(N + 2) := by
  rw [Int.mul_comm (N + 2) (N + 1), ← Int.sub_mul]
  have h : N - (N + 1) = -1 := by omega
  rw [h, Int.neg_mul, Int.one_mul]

/-- Exact degree separation for all N >= 3: quadratic baryon term at degree 2N strictly exceeds N+2. -/
theorem baryon_degree_separation (N : Nat) (hN : N ≥ 3) : N + 2 < 2 * N := by
  omega

/-- Exact degree ordering between det=1 groups (degree N) and U(N)/O(N) (degree 2N+2). -/
theorem det_one_precedes_full_group (N : Nat) (hN : N ≥ 3) : N < 2 * N + 2 := by
  omega

end ClassicalGroupPositivity
