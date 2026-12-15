namespace ClassicalGroupPositivity

/-- Exact 4x4 symmetric Toeplitz determinant det([a_{|j-k|}]_{0<=j,k<4}) expanded over Int. -/
def det4Toeplitz (a0 a1 a2 a3 : Int) : Int :=
  let m00 :=
    a0 * (a0 * a0 - a1 * a1) - a1 * (a1 * a0 - a2 * a1) + a2 * (a1 * a1 - a0 * a2)
  let m01 :=
    a1 * (a0 * a0 - a1 * a1) - a1 * (a2 * a0 - a3 * a1) + a2 * (a2 * a1 - a0 * a3)
  let m02 :=
    a1 * (a1 * a0 - a2 * a1) - a0 * (a2 * a0 - a3 * a1) + a2 * (a2 * a2 - a1 * a3)
  let m03 :=
    a1 * (a1 * a1 - a0 * a2) - a0 * (a2 * a1 - a0 * a3) + a1 * (a2 * a2 - a1 * a3)
  a0 * m00 - a1 * m01 + a2 * m02 - a3 * m03

/-- 2x2 minus Hankel-Toeplitz factor det([a_{|j-k|} - a_{j+k+1}]_{0<=j,k<2}). -/
def det2Minus (a0 a1 a2 a3 : Int) : Int :=
  (a0 - a1) * (a0 - a3) - (a1 - a2) * (a1 - a2)

/-- 2x2 plus Hankel-Toeplitz factor det([a_{|j-k|} + a_{j+k+1}]_{0<=j,k<2}). -/
def det2Plus (a0 a1 a2 a3 : Int) : Int :=
  (a0 + a1) * (a0 + a3) - (a1 + a2) * (a1 + a2)

/-- Exact 2x2 centrosymmetric Toeplitz factorization (Theorem 3(a), m = 1). -/
theorem centrosymmetric_det2 (a0 a1 : Int) :
    a0 * a0 - a1 * a1 = (a0 - a1) * (a0 + a1) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm a1 a0]
  omega

/-- Exact 4x4 centrosymmetric Toeplitz factorization in Z[a0, a1, a2, a3] (Theorem 3(a), m = 2).
    Constructive proof (zero Classical.choice) via ac_rfl monomial canonicalization. -/
theorem centrosymmetric_det4 (a0 a1 a2 a3 : Int) :
    det4Toeplitz a0 a1 a2 a3 = det2Minus a0 a1 a2 a3 * det2Plus a0 a1 a2 a3 := by
  unfold det4Toeplitz det2Minus det2Plus
  let m0000 := a0 * (a0 * (a0 * a0))
  let m0011 := a0 * (a0 * (a1 * a1))
  let m0022 := a0 * (a0 * (a2 * a2))
  let m0033 := a0 * (a0 * (a3 * a3))
  let m0112 := a0 * (a1 * (a1 * a2))
  let m0123 := a0 * (a1 * (a2 * a3))
  let m1111 := a1 * (a1 * (a1 * a1))
  let m1113 := a1 * (a1 * (a1 * a3))
  let m1122 := a1 * (a1 * (a2 * a2))
  let m1133 := a1 * (a1 * (a3 * a3))
  let m2222 := a2 * (a2 * (a2 * a2))
  let m1223 := a1 * (a2 * (a2 * a3))
  have target_lhs :
      a0 * (a0 * (a0 * a0 - a1 * a1) - a1 * (a1 * a0 - a2 * a1) + a2 * (a1 * a1 - a0 * a2)) -
      a1 * (a1 * (a0 * a0 - a1 * a1) - a1 * (a2 * a0 - a3 * a1) + a2 * (a2 * a1 - a0 * a3)) +
      a2 * (a1 * (a1 * a0 - a2 * a1) - a0 * (a2 * a0 - a3 * a1) + a2 * (a2 * a2 - a1 * a3)) -
      a3 * (a1 * (a1 * a1 - a0 * a2) - a0 * (a2 * a1 - a0 * a3) + a1 * (a2 * a2 - a1 * a3))
      = m0000 - 3 * m0011 - 2 * m0022 - m0033 + 4 * m0112 + 4 * m0123
        + m1111 - 2 * m1113 - 2 * m1122 + m1133 + m2222 - 2 * m1223 := by
    simp only [m0000, m0011, m0022, m0033, m0112, m0123, m1111, m1113, m1122, m1133, m2222, m1223]
    simp only [Int.mul_sub, Int.mul_add]
    have s1 : a0 * (a1 * (a1 * a0)) = a0 * (a0 * (a1 * a1)) := by ac_rfl
    have s2 : a0 * (a1 * (a2 * a1)) = a0 * (a1 * (a1 * a2)) := by ac_rfl
    have s3 : a0 * (a2 * (a1 * a1)) = a0 * (a1 * (a1 * a2)) := by ac_rfl
    have s4 : a0 * (a2 * (a0 * a2)) = a0 * (a0 * (a2 * a2)) := by ac_rfl
    have s5 : a1 * (a1 * (a0 * a0)) = a0 * (a0 * (a1 * a1)) := by ac_rfl
    have s6 : a1 * (a1 * (a2 * a0)) = a0 * (a1 * (a1 * a2)) := by ac_rfl
    have s7 : a1 * (a1 * (a3 * a1)) = a1 * (a1 * (a1 * a3)) := by ac_rfl
    have s8 : a1 * (a2 * (a2 * a1)) = a1 * (a1 * (a2 * a2)) := by ac_rfl
    have s9 : a1 * (a2 * (a0 * a3)) = a0 * (a1 * (a2 * a3)) := by ac_rfl
    have s10 : a2 * (a1 * (a1 * a0)) = a0 * (a1 * (a1 * a2)) := by ac_rfl
    have s11 : a2 * (a1 * (a2 * a1)) = a1 * (a1 * (a2 * a2)) := by ac_rfl
    have s12 : a2 * (a0 * (a2 * a0)) = a0 * (a0 * (a2 * a2)) := by ac_rfl
    have s13 : a2 * (a0 * (a3 * a1)) = a0 * (a1 * (a2 * a3)) := by ac_rfl
    have s14 : a2 * (a2 * (a1 * a3)) = a1 * (a2 * (a2 * a3)) := by ac_rfl
    have s15 : a3 * (a1 * (a1 * a1)) = a1 * (a1 * (a1 * a3)) := by ac_rfl
    have s16 : a3 * (a1 * (a0 * a2)) = a0 * (a1 * (a2 * a3)) := by ac_rfl
    have s17 : a3 * (a0 * (a2 * a1)) = a0 * (a1 * (a2 * a3)) := by ac_rfl
    have s18 : a3 * (a0 * (a0 * a3)) = a0 * (a0 * (a3 * a3)) := by ac_rfl
    have s19 : a3 * (a1 * (a2 * a2)) = a1 * (a2 * (a2 * a3)) := by ac_rfl
    have s20 : a3 * (a1 * (a1 * a3)) = a1 * (a1 * (a3 * a3)) := by ac_rfl
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20]
    omega
  have target_rhs :
      ((a0 - a1) * (a0 - a3) - (a1 - a2) * (a1 - a2)) *
        ((a0 + a1) * (a0 + a3) - (a1 + a2) * (a1 + a2))
      = m0000 - 3 * m0011 - 2 * m0022 - m0033 + 4 * m0112 + 4 * m0123
        + m1111 - 2 * m1113 - 2 * m1122 + m1133 + m2222 - 2 * m1223 := by
    let E := a0 * a0 - a1 * a1 - a2 * a2 + a1 * a3
    let O := a0 * a3 + a0 * a1 - 2 * (a1 * a2)
    have hM : (a0 - a1) * (a0 - a3) - (a1 - a2) * (a1 - a2) = E - O := by
      simp only [E, O, Int.sub_mul, Int.mul_sub, Int.mul_comm a1 a0, Int.mul_comm a2 a1]
      omega
    have hP : (a0 + a1) * (a0 + a3) - (a1 + a2) * (a1 + a2) = E + O := by
      simp only [E, O, Int.add_mul, Int.mul_add, Int.mul_comm a1 a0, Int.mul_comm a2 a1]
      omega
    rw [hM, hP, ← centrosymmetric_det2 E O]
    have hE2 : E * E = m0000 - 2 * m0011 - 2 * m0022 + 2 * (a0 * (a0 * (a1 * a3)))
        + m1111 + 2 * m1122 - 2 * m1113 + m2222 - 2 * m1223 + m1133 := by
      simp only [E, m0000, m0011, m0022, m1111, m1122, m1113, m2222, m1223, m1133]
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]
      have e1 : a1 * (a1 * (a0 * a0)) = a0 * (a0 * (a1 * a1)) := by ac_rfl
      have e2 : a2 * (a2 * (a0 * a0)) = a0 * (a0 * (a2 * a2)) := by ac_rfl
      have e3 : a1 * (a3 * (a0 * a0)) = a0 * (a0 * (a1 * a3)) := by ac_rfl
      have e4 : a2 * (a2 * (a1 * a1)) = a1 * (a1 * (a2 * a2)) := by ac_rfl
      have e5 : a1 * (a3 * (a1 * a1)) = a1 * (a1 * (a1 * a3)) := by ac_rfl
      have e7 : a2 * (a2 * (a1 * a3)) = a1 * (a2 * (a2 * a3)) := by ac_rfl
      have e8 : a1 * (a3 * (a2 * a2)) = a1 * (a2 * (a2 * a3)) := by ac_rfl
      have e9 : a1 * (a3 * (a1 * a3)) = a1 * (a1 * (a3 * a3)) := by ac_rfl
      rw [e1, e2, e3, e4, e5, e7, e8, e9]
      omega
    have hO2 : O * O = m0033 + 2 * (a0 * (a0 * (a1 * a3))) + m0011
        - 4 * m0123 - 4 * m0112 + 4 * m1122 := by
      simp only [O, m0033, m0011, m0123, m0112, m1122]
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]
      have o1 : a0 * (a3 * (a0 * a3)) = a0 * (a0 * (a3 * a3)) := by ac_rfl
      have o2 : a0 * (a3 * (a0 * a1)) = a0 * (a0 * (a1 * a3)) := by ac_rfl
      have o3 : a0 * (a1 * (a0 * a3)) = a0 * (a0 * (a1 * a3)) := by ac_rfl
      have o4 : a0 * (a1 * (a0 * a1)) = a0 * (a0 * (a1 * a1)) := by ac_rfl
      have o5 : a0 * (a3 * (2 * (a1 * a2))) = 2 * (a0 * (a1 * (a2 * a3))) := by ac_rfl
      have o6 : 2 * (a1 * (a2 * (a0 * a3))) = 2 * (a0 * (a1 * (a2 * a3))) := by ac_rfl
      have o7 : a0 * (a1 * (2 * (a1 * a2))) = 2 * (a0 * (a1 * (a1 * a2))) := by ac_rfl
      have o8 : 2 * (a1 * (a2 * (a0 * a1))) = 2 * (a0 * (a1 * (a1 * a2))) := by ac_rfl
      have o9 : 2 * (a1 * (a2 * (2 * (a1 * a2)))) = 4 * (a1 * (a1 * (a2 * a2))) := by
        have h4 : (4 : Int) = 2 * 2 := rfl
        rw [h4]; ac_rfl
      rw [o1, o2, o3, o4, o5, o6, o7, o8, o9]
      omega
    rw [hE2, hO2]
    omega
  exact target_lhs.trans target_rhs.symm

/-- Exact Morse-Bott codimension for U(2m): dim U(2m) - dim Gr_C(m, 2m) = 2 m^2. -/
theorem morse_bott_UN_codim (m : Nat) :
    4 * m * m - 2 * m * m = 2 * (m * m) := by
  have h1 : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
  have h2 : 2 * m * m = 2 * (m * m) := Nat.mul_assoc 2 m m
  rw [h1, h2]
  omega

/-- Exact Morse-Bott codimension for Sp(2m): dim Sp(2m) - dim Gr_H(m, 2m) = 2 (2m^2 + m). -/
theorem morse_bott_Spn_codim (m : Nat) :
    2 * m * (4 * m + 1) - 4 * m * m = 2 * (2 * m * m + m) := by
  have h1 : 2 * m * (4 * m + 1) = 8 * (m * m) + 2 * m := by
    rw [Nat.mul_add, Nat.mul_one]
    have h8 : 2 * m * (4 * m) = 8 * (m * m) := by
      have : (8 : Nat) = 2 * 4 := rfl
      rw [this]; ac_rfl
    omega
  have h2 : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
  have h3 : 2 * (2 * m * m + m) = 4 * (m * m) + 2 * m := by
    rw [Nat.mul_add, Nat.mul_assoc 2 m m]
    have h4 : 2 * (2 * (m * m)) = 4 * (m * m) := by
      have : (4 : Nat) = 2 * 2 := rfl
      rw [this]; ac_rfl
    omega
  omega

/-- Exact Morse-Bott codimension for SO(4m): dim SO(4m) - dim Gr_R(2m, 4m) = 2 (2m^2 - m). -/
theorem morse_bott_SO4m_codim (m : Nat) :
    2 * m * (4 * m - 1) - 4 * m * m = 2 * (2 * m * m - m) := by
  cases m with
  | zero => rfl
  | succ k =>
    have h1 : 2 * (k + 1) * (4 * (k + 1) - 1) = 8 * ((k + 1) * (k + 1)) - 2 * (k + 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have h8 : 2 * (k + 1) * (4 * (k + 1)) = 8 * ((k + 1) * (k + 1)) := by
        have : (8 : Nat) = 2 * 4 := rfl
        rw [this]; ac_rfl
      omega
    have h2 : 4 * (k + 1) * (k + 1) = 4 * ((k + 1) * (k + 1)) := Nat.mul_assoc 4 (k + 1) (k + 1)
    have h3 : 2 * (2 * (k + 1) * (k + 1) - (k + 1)) = 4 * ((k + 1) * (k + 1)) - 2 * (k + 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_assoc 2 (k + 1) (k + 1)]
      have h4 : 2 * (2 * ((k + 1) * (k + 1))) = 4 * ((k + 1) * (k + 1)) := by
        have : (4 : Nat) = 2 * 2 := rfl
        rw [this]; ac_rfl
      omega
    have hge : 2 * (k + 1) ≤ 4 * ((k + 1) * (k + 1)) := by
      have hsq : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
      omega
    omega

/-- Exact Morse-Bott codimension for O(2m): dim O(2m) - dim Gr_R(m, 2m) = m(m - 1), always even. -/
theorem morse_bott_O2m_codim (m : Nat) :
    m * (2 * m - 1) - m * m = m * (m - 1) := by
  cases m with
  | zero => rfl
  | succ k =>
    have hsub : 2 * (k + 1) - 1 = (k + 1) + k := by omega
    have h1 : (k + 1) * (2 * (k + 1) - 1) = (k + 1) * (k + 1) + (k + 1) * k := by
      rw [hsub, Nat.mul_add]
    have h2 : k + 1 - 1 = k := by omega
    rw [h1, h2]
    omega

theorem morse_bott_O2m_codim_even (m : Nat) : 2 ∣ m * (m - 1) := by
  cases m with
  | zero => exact ⟨0, rfl⟩
  | succ k =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · refine ⟨(k + 1) * (k / 2), ?_⟩
      have hk : k = 2 * (k / 2) := by omega
      conv => lhs; arg 2; rw [hk]
      ac_rfl
    · refine ⟨(k / 2 + 1) * k, ?_⟩
      have hk1 : k + 1 = 2 * (k / 2 + 1) := by omega
      conv => lhs; arg 1; rw [hk1]
      ac_rfl

/-- Exact +1 codimension dominance gap between O^+(2m) and O^-(2m) for both parities of m. -/
theorem morse_bott_O_even_subleading_gap (k : Nat) :
    (4 * k * k - 2 * k + 1) - (4 * k * k - 2 * k) = 1 := by
  omega

theorem morse_bott_O_odd_subleading_gap (k : Nat) :
    (4 * k * k + 2 * k + 1) - (4 * k * k + 2 * k) = 1 := by
  omega

/-- Exact mod-4 determinant criterion for balanced involution diag(I_n, -I_n) in SO(2n), SU(2n). -/
theorem balanced_involution_det_mod4 (n : Nat) :
    ((-1 : Int) ^ n = 1) ↔ n % 2 = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    constructor
    · intro h
      have hk : (-1 : Int) ^ k = -1 := by omega
      have hne : ¬ (k % 2 = 0) := by
        intro h0
        have h1 := ih.mpr h0
        omega
      omega
    · intro h
      have hne : ¬ (k % 2 = 0) := by omega
      have hk_ne : (-1 : Int) ^ k ≠ 1 := fun h1 => hne (ih.mp h1)
      have hpm : ∀ m : Nat, (-1 : Int) ^ m = 1 ∨ (-1 : Int) ^ m = -1 := by
        intro m
        induction m with
        | zero => left; rfl
        | succ j ihj =>
          rw [Int.pow_succ]
          rcases ihj with h1 | h2
          · right; rw [h1]; rfl
          · left; rw [h2]; rfl
      rcases hpm k with h1 | h2
      · exact absurd h1 hk_ne
      · rw [h2]; rfl

end ClassicalGroupPositivity
