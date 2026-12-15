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

-- Lie-algebra normal codimension formulas d_perp(p, q) = dim g_p + dim g_q
def uCodim (p q : Nat) : Nat := p * p + q * q
def spCodim (p q : Nat) : Nat := p * (2 * p + 1) + q * (2 * q + 1)
def oCodim (p q : Nat) : Nat := p * (p - 1) / 2 + q * (q - 1) / 2

theorem even_mul_pred (n : Nat) : 2 ∣ n * (n - 1) := by
  cases n with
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

/-- Balanced codimension for U(2m): dim u(m) + dim u(m) = 2 m^2. -/
theorem codim_UN_balanced (m : Nat) : uCodim m m = 2 * (m * m) := by
  unfold uCodim; omega

/-- Subleading codimension gap for U(2m): uCodim(m+1, m-1) = uCodim(m, m) + 2 (giving O(r^{-1})). -/
theorem codim_UN_subleading_gap (m : Nat) (hm : m ≥ 1) :
    uCodim (m + 1) (m - 1) = uCodim m m + 2 := by
  unfold uCodim
  cases m with
  | zero => omega
  | succ k =>
    have h1 : (k + 2) * (k + 2) = (k + 1) * (k + 1) + 2 * (k + 1) + 1 := by
      have : k + 2 = (k + 1) + 1 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have h2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, h1]
    omega

/-- Balanced codimension for Sp(2m): dim sp(m) + dim sp(m) = 2 (2m^2 + m). -/
theorem codim_Spn_balanced (m : Nat) : spCodim m m = 2 * (2 * (m * m) + m) := by
  unfold spCodim
  rw [Nat.mul_add, Nat.mul_one]
  have h2 : m * (2 * m) = 2 * (m * m) := by ac_rfl
  rw [h2]; omega

/-- Subleading codimension gap for Sp(2m): spCodim(m+1, m-1) = spCodim(m, m) + 4
    (subleading stratum O(r^{-2}), leaving internal O(r^{-1}) remainder in Theorem 4(a)). -/
theorem codim_Spn_subleading_gap (m : Nat) (hm : m ≥ 1) :
    spCodim (m + 1) (m - 1) = spCodim m m + 4 := by
  unfold spCodim
  cases m with
  | zero => omega
  | succ k =>
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have ha : (k + 2) * (2 * (k + 2) + 1) = 2 * (k * k) + 9 * k + 10 := by
      have : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2k : k * (2 * k) = 2 * (k * k) := by ac_rfl
      omega
    have hb : k * (2 * k + 1) = 2 * (k * k) + k := by
      rw [Nat.mul_add, Nat.mul_one]
      have h2k : k * (2 * k) = 2 * (k * k) := by ac_rfl
      omega
    have hc : (k + 1) * (2 * (k + 1) + 1) = 2 * (k * k) + 5 * k + 3 := by
      have : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
      have h2k : k * (2 * k) = 2 * (k * k) := by ac_rfl
      omega
    rw [ha, hb, hc]; omega

/-- Balanced codimension for O(2m): dim o(m) + dim o(m) = m(m - 1). -/
theorem codim_O2m_balanced (m : Nat) : oCodim m m = m * (m - 1) := by
  unfold oCodim
  rcases even_mul_pred m with ⟨t, ht⟩
  rw [ht, Nat.mul_div_cancel_left t (by omega)]
  omega

/-- Balanced codimension for SO(4m): dim o(2m) + dim o(2m) = 2 (2m^2 - m). -/
theorem codim_SO4m_balanced (m : Nat) : oCodim (2 * m) (2 * m) = 2 * (2 * (m * m) - m) := by
  rw [codim_O2m_balanced]
  cases m with
  | zero => rfl
  | succ k =>
    have h1 : 2 * (k + 1) * (2 * (k + 1) - 1) = 4 * ((k + 1) * (k + 1)) - 2 * (k + 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have h4 : 2 * (k + 1) * (2 * (k + 1)) = 4 * ((k + 1) * (k + 1)) := by
        have : (4 : Nat) = 2 * 2 := rfl
        rw [this]; ac_rfl
      rw [h4]
    have h2 : 2 * (2 * ((k + 1) * (k + 1)) - (k + 1)) = 4 * ((k + 1) * (k + 1)) - 2 * (k + 1) := by
      rw [Nat.mul_sub_left_distrib]
      have h4 : 2 * (2 * ((k + 1) * (k + 1))) = 4 * ((k + 1) * (k + 1)) := by
        have : (4 : Nat) = 2 * 2 := rfl
        rw [this]; ac_rfl
      rw [h4]
    rw [h1, h2]

/-- Exact +1 codimension gap in O(2m) between balanced (m, m) and opposite-coset (m+1, m-1)
    for all m >= 1 (yielding the O(r^{-1/2}) relative correction in Theorem 4(a)). -/
theorem codim_O2m_subleading_gap (m : Nat) (hm : m ≥ 1) :
    oCodim (m + 1) (m - 1) = oCodim m m + 1 := by
  rw [codim_O2m_balanced]
  unfold oCodim
  cases m with
  | zero => omega
  | succ k =>
    have hsub1 : k + 2 - 1 = k + 1 := by omega
    have hsub2 : k + 1 - 1 = k := by omega
    rw [hsub1, hsub2]
    rcases even_mul_pred (k + 2) with ⟨t1, ht1⟩
    rcases even_mul_pred k with ⟨t2, ht2⟩
    have h1' : (k + 2) * (k + 1) = 2 * t1 := by rw [← hsub1]; exact ht1
    rw [h1', ht2, Nat.mul_div_cancel_left t1 (by omega), Nat.mul_div_cancel_left t2 (by omega)]
    -- Check 2 * (t1 + t2) = (k+2)*(k+1) + k*(k-1) = 2*(k+1)*k + 2!
    have hsum : (k + 2) * (k + 1) + k * (k - 1) = 2 * ((k + 1) * k) + 2 := by
      cases k with
      | zero => rfl
      | succ j =>
        have hj : j + 1 - 1 = j := by omega
        rw [hj]
        have p1 : (j + 3) * (j + 2) = j * j + 5 * j + 6 := by
          have : j + 3 = j + 3 := rfl
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have p2 : (j + 1) * j = j * j + j := by
          rw [Nat.add_mul, Nat.one_mul]
        have p3 : (j + 2) * (j + 1) = j * j + 3 * j + 2 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
        rw [p1, p2, p3]; omega
    omega

/-- Exact +4 codimension gap in SO(4m) between balanced (2m, 2m) and next even-parity (2m+2, 2m-2)
    for all m >= 1 (yielding the O(r^{-1}) remainder in Theorem 4(a)). -/
theorem codim_SO4m_subleading_gap (m : Nat) (hm : m ≥ 1) :
    oCodim (2 * m + 2) (2 * m - 2) = oCodim (2 * m) (2 * m) + 4 := by
  rw [codim_O2m_balanced]
  unfold oCodim
  cases m with
  | zero => omega
  | succ k =>
    have hs1 : 2 * (k + 1) + 2 - 1 = 2 * k + 3 := by omega
    have hs2 : 2 * (k + 1) - 2 = 2 * k := by omega
    have hs3 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    rw [hs1, hs2, hs3]
    rcases even_mul_pred (2 * k + 4) with ⟨t1, ht1⟩
    rcases even_mul_pred (2 * k) with ⟨t2, ht2⟩
    have h1' : (2 * k + 4) * (2 * k + 3) = 2 * t1 := by
      have : 2 * k + 4 - 1 = 2 * k + 3 := by omega
      rw [← this]; exact ht1
    rw [h1', ht2, Nat.mul_div_cancel_left t1 (by omega), Nat.mul_div_cancel_left t2 (by omega)]
    have hsum : (2 * k + 4) * (2 * k + 3) + 2 * k * (2 * k - 1)
        = 2 * (2 * (k + 1) * (2 * (k + 1) - 1)) + 8 := by
      cases k with
      | zero => rfl
      | succ j =>
        have h2j1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        have h2j3 : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
        have h2j4 : 2 * (j + 1) + 4 = 2 * j + 6 := by omega
        have h2j5 : 2 * (j + 1) + 3 = 2 * j + 5 := by omega
        rw [h2j1, h2j3, h2j4, h2j5]
        have q1 : (2 * j + 6) * (2 * j + 5) = 4 * (j * j) + 22 * j + 30 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have h4 : 2 * j * (2 * j) = 4 * (j * j) := by
            have : (4 : Nat) = 2 * 2 := rfl
            rw [this]; ac_rfl
          omega
        have q2 : 2 * (j + 1) * (2 * j + 1) = 4 * (j * j) + 6 * j + 2 := by
          have : 2 * (j + 1) = 2 * j + 2 := by omega
          rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          have h4 : 2 * j * (2 * j) = 4 * (j * j) := by
            have : (4 : Nat) = 2 * 2 := rfl
            rw [this]; ac_rfl
          omega
        have q3 : 2 * (j + 2) * (2 * j + 3) = 4 * (j * j) + 14 * j + 12 := by
          have : 2 * (j + 2) = 2 * j + 4 := by omega
          rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have h4 : 2 * j * (2 * j) = 4 * (j * j) := by
            have : (4 : Nat) = 2 * 2 := rfl
            rw [this]; ac_rfl
          omega
        rw [q1, q2, q3]; omega
    omega

/-- Determinant sign parity criterion for balanced involution diag(I_n, -I_n): (-1)^n = 1 <-> 2 | n. -/
theorem balanced_involution_det_parity (n : Nat) :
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
