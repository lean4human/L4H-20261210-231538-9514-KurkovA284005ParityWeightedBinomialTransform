import Target


/-- Permutations whose strict excedances at positions from `c` on are prescribed by `b`. -/
noncomputable def Kurkov.K (b : ℕ → Bool) (c M : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin M) //
    ∀ j : Fin M, c ≤ j.val → (j < σ j ↔ b (j.val - c) = true)}

def Kurkov.cons (e : Bool) (b : ℕ → Bool) : ℕ → Bool
  | 0 => e
  | n + 1 => b n

theorem Kurkov.K_base (b : ℕ → Bool) (c : ℕ) : Kurkov.K b c c = c.factorial := by
  unfold Kurkov.K
  have : ∀ σ : Equiv.Perm (Fin c),
      ∀ j : Fin c, c ≤ j.val → (j < σ j ↔ b (j.val - c) = true) :=
    fun σ j h => absurd j.isLt (by omega)
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv this), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

theorem Kurkov.K_split (b : ℕ → Bool) (c M : ℕ) (h : c < M) :
    Kurkov.K (Kurkov.cons true b) c M + Kurkov.K (Kurkov.cons false b) c M
      = Kurkov.K b (c + 1) M := by
  classical
  unfold Kurkov.K
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (H | H) <;> intro j hj <;> have := H j (by omega) <;>
        rw [show j.val - c = (j.val - (c + 1)) + 1 by omega] at this <;> exact this
    · intro H
      by_cases hc : (⟨c, h⟩ : Fin M) < σ ⟨c, h⟩
      · left
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with e | e
        · obtain rfl : j = ⟨c, h⟩ := Fin.ext e.symm
          simpa [Kurkov.cons] using hc
        · rw [show j.val - c = (j.val - (c + 1)) + 1 by omega]
          exact H j e
      · right
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with e | e
        · obtain rfl : j = ⟨c, h⟩ := Fin.ext e.symm
          simpa [Kurkov.cons] using hc
        · rw [show j.val - c = (j.val - (c + 1)) + 1 by omega]
          exact H j e
  · rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have a := h1 ⟨c, h⟩ le_rfl
    have b := h2 ⟨c, h⟩ le_rfl
    simp [Kurkov.cons] at a b
    exact absurd a (not_lt.mpr b)

/-- Insert position `p` with value `v`. -/
def Kurkov.ins {M : ℕ} (p v : Fin (M + 1)) (τ : Equiv.Perm (Fin M)) :
    Equiv.Perm (Fin (M + 1)) :=
  (finSuccEquiv' p).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' v).symm)

theorem Kurkov.ins_self {M : ℕ} (p v : Fin (M + 1)) (τ : Equiv.Perm (Fin M)) :
    Kurkov.ins p v τ p = v := by
  simp [Kurkov.ins]

theorem Kurkov.ins_above {M : ℕ} (p v : Fin (M + 1)) (τ : Equiv.Perm (Fin M)) (j : Fin M) :
    Kurkov.ins p v τ (p.succAbove j) = v.succAbove (τ j) := by
  simp [Kurkov.ins]

theorem Kurkov.ins_surj {M : ℕ} (p : Fin (M + 1)) (σ : Equiv.Perm (Fin (M + 1))) :
    ∃ τ, Kurkov.ins p (σ p) τ = σ := by
  have h : ∀ j : Fin M, ∃ k : Fin M, (σ p).succAbove k = σ (p.succAbove j) := fun j =>
    Fin.exists_succAbove_eq (fun e => Fin.succAbove_ne p j (σ.injective e))
  choose f hf using h
  have inj : Function.Injective f := by
    intro a b e
    have := (hf a).symm.trans ((congrArg _ e).trans (hf b))
    exact Fin.succAbove_right_injective (σ.injective this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  ext x
  rcases Fin.eq_self_or_eq_succAbove p x with rfl | ⟨j, rfl⟩
  · rw [Kurkov.ins_self]
  · rw [Kurkov.ins_above]
    simp [hf]

theorem Kurkov.ins_inj {M : ℕ} (p v : Fin (M + 1)) : Function.Injective (Kurkov.ins p v) := by
  intro a b e
  ext j
  have := congrArg (fun s : Equiv.Perm (Fin (M + 1)) => s (p.succAbove j)) e
  simp only [Kurkov.ins_above] at this
  rw [Fin.succAbove_right_injective this]

theorem Kurkov.ins_lt {M : ℕ} (p v : Fin (M + 1)) (τ : Equiv.Perm (Fin M)) (j : Fin M)
    (hv : v ≤ p) (hj : p.val ≤ j.val) :
    p.succAbove j < Kurkov.ins p v τ (p.succAbove j) ↔ j < τ j := by
  rw [Kurkov.ins_above, Fin.succAbove_of_le_castSucc p j (by
    rw [Fin.le_def]; simpa using hj)]
  have hv' : v.val ≤ p.val := hv
  rcases lt_or_ge (τ j).castSucc v with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at *
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    simp only [Fin.lt_def, Fin.val_succ]
    omega

theorem Kurkov.K_false (b : ℕ → Bool) (c M : ℕ) (h : c ≤ M) :
    Kurkov.K (Kurkov.cons false b) c (M + 1) = (c + 1) * Kurkov.K b c M := by
  classical
  unfold Kurkov.K
  let p : Fin (M + 1) := ⟨c, by omega⟩
  have hab : ∀ j : Fin M, c ≤ (p.succAbove j).val → c ≤ j.val := by
    intro j hj
    by_contra hlt
    rw [Fin.succAbove_of_castSucc_lt p j (by rw [Fin.lt_def]; simp [p]; omega)] at hj
    simp at hj
    omega
  have hval : ∀ j : Fin M, c ≤ j.val → (p.succAbove j).val = j.val + 1 := by
    intro j hj
    rw [Fin.succAbove_of_le_castSucc p j (by rw [Fin.le_def]; simpa [p] using hj)]
    simp
  let F : Fin (c + 1) × {τ : Equiv.Perm (Fin M) //
      ∀ j : Fin M, c ≤ j.val → (j < τ j ↔ b (j.val - c) = true)} →
      {σ : Equiv.Perm (Fin (M + 1)) //
      ∀ j : Fin (M + 1), c ≤ j.val → (j < σ j ↔ Kurkov.cons false b (j.val - c) = true)} :=
    fun x => ⟨Kurkov.ins p ⟨x.1.val, by omega⟩ x.2.1, by
      intro j hj
      rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨k, rfl⟩
      · rw [Kurkov.ins_self]
        simp only [p, Nat.sub_self, Kurkov.cons, Fin.lt_def]
        have := x.1.isLt
        simp
        omega
      · have hk := hab k hj
        rw [Kurkov.ins_lt p _ _ k (by rw [Fin.le_def]; simp [p]; omega) hk, hval k hk,
          x.2.2 k hk, show k.val + 1 - c = (k.val - c) + 1 by omega]
        rfl⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨v, τ, hτ⟩ ⟨w, ρ, hρ⟩ e
      have e' := congrArg Subtype.val e
      simp only [F] at e'
      have h1 := congrArg (fun s : Equiv.Perm (Fin (M + 1)) => s p) e'
      simp only [Kurkov.ins_self] at h1
      obtain rfl : v = w := Fin.ext (by simpa using h1)
      have h2 := Kurkov.ins_inj _ _ e'
      subst h2
      rfl
    · rintro ⟨σ, hσ⟩
      have hp : (σ p).val ≤ c := by
        have := hσ p le_rfl
        simp only [p, Nat.sub_self, Kurkov.cons, Fin.lt_def] at this
        simpa using this
      obtain ⟨τ, hτ⟩ := Kurkov.ins_surj p σ
      refine ⟨⟨⟨(σ p).val, by omega⟩, τ, ?_⟩, Subtype.ext hτ⟩
      intro j hj
      rw [← Kurkov.ins_lt p (σ p) τ j hp hj, hτ, hσ _ (by rw [hval j hj]; omega), hval j hj,
        show j.val + 1 - c = (j.val - c) + 1 by omega]
      rfl
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_fin]


def Kurkov.beta (W k : ℕ) : ℕ → Bool := fun j => decide (j < W) && k.testBit (W - 1 - j)

def Kurkov.wt (m : ℕ) : ℕ := (Nat.digits 2 m).sum

theorem Kurkov.wt_step (m : ℕ) : Kurkov.wt m = m % 2 + Kurkov.wt (m / 2) := by
  unfold Kurkov.wt
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

theorem Kurkov.wt_zero : Kurkov.wt 0 = 0 := by simp [Kurkov.wt]

theorem Kurkov.wt_top (t : ℕ) : ∀ x, x < 2 ^ t → Kurkov.wt (2 ^ t + x) = 1 + Kurkov.wt x := by
  induction t with
  | zero =>
    intro x hx
    obtain rfl : x = 0 := by simpa using hx
    simp [Kurkov.wt]
  | succ t ih =>
    intro x hx
    rw [pow_succ] at *
    rw [Kurkov.wt_step (2 ^ t * 2 + x), Kurkov.wt_step x,
      show (2 ^ t * 2 + x) % 2 = x % 2 by omega,
      show (2 ^ t * 2 + x) / 2 = 2 ^ t + x / 2 by omega, ih (x / 2) (by omega)]
    ring

theorem Kurkov.wt_shift (W i x : ℕ) (hi : i ≤ W) (hx : x < 2 ^ W) :
    Kurkov.wt ((2 ^ W + x) / 2 ^ i) = 1 + Kurkov.wt (x / 2 ^ i) := by
  have e : 2 ^ W = 2 ^ i * 2 ^ (W - i) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mul_add_div (by positivity), Kurkov.wt_top]
  rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← e]
  exact hx

/-- Parity of a binomial coefficient after splitting off the top binary digit. -/
theorem Kurkov.choose_top (W : ℕ) : ∀ (e d n k : ℕ), n < 2 ^ W → k < 2 ^ W →
    (2 ^ W * e + n).choose (2 ^ W * d + k) ≡ e.choose d * n.choose k [MOD 2] := by
  induction W with
  | zero =>
    intro e d n k hn hk
    obtain rfl : n = 0 := by simpa using hn
    obtain rfl : k = 0 := by simpa using hk
    simpa using Nat.ModEq.refl _
  | succ W ih =>
    intro e d n k hn hk
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
      (n := 2 ^ (W + 1) * e + n) (k := 2 ^ (W + 1) * d + k)
    have h2 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := k)
    have p2 : ∀ a b, 2 ^ (W + 1) * a + b = 2 * (2 ^ W * a) + b := fun a b => by rw [pow_succ]; ring
    rw [p2, p2, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mul_add_div (by norm_num),
      Nat.mul_add_div (by norm_num)] at h1
    rw [pow_succ] at hn hk
    have h3 := ih e d (n / 2) (k / 2) (by omega) (by omega)
    rw [p2, p2]
    refine h1.trans ((h3.mul_left _).trans ?_)
    have h4 := (h2.symm).mul_left (e.choose d)
    rw [mul_left_comm]
    exact h4

theorem Kurkov.beta_low (W k : ℕ) (h : k < 2 ^ W) :
    Kurkov.beta (W + 1) k = Kurkov.cons false (Kurkov.beta W k) := by
  funext j
  cases j with
  | zero => simp [Kurkov.beta, Kurkov.cons, Nat.testBit_lt_two_pow h]
  | succ j =>
    simp only [Kurkov.beta, Kurkov.cons]
    rw [show W + 1 - 1 - (j + 1) = W - 1 - j by omega]
    simp

theorem Kurkov.beta_high (W k : ℕ) (h : k < 2 ^ W) :
    Kurkov.beta (W + 1) (2 ^ W + k) = Kurkov.cons true (Kurkov.beta W k) := by
  funext j
  cases j with
  | zero => simp [Kurkov.beta, Kurkov.cons, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
  | succ j =>
    simp only [Kurkov.beta, Kurkov.cons]
    by_cases hj : j < W
    · rw [show W + 1 - 1 - (j + 1) = W - 1 - j by omega,
        Nat.testBit_two_pow_add_gt (by omega)]
      simp
    · simp [hj]

noncomputable def Kurkov.F (W n c : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (2 ^ W), (n.choose k % 2) * Kurkov.K (Kurkov.beta W k) c (c + W + 1)

theorem Kurkov.F_eq (W : ℕ) : ∀ n c, n < 2 ^ W →
    Kurkov.F W n c = (c + 1).factorial * ∏ i ∈ Finset.range W, (1 + c + Kurkov.wt (n / 2 ^ i)) := by
  induction W with
  | zero =>
    intro n c hn
    obtain rfl : n = 0 := by simpa using hn
    have : Kurkov.beta 0 0 = Kurkov.cons false (Kurkov.beta 0 0) := by
      funext j; cases j <;> simp [Kurkov.beta, Kurkov.cons]
    simp only [Kurkov.F, pow_zero, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.prod_empty, add_zero]
    rw [this, Kurkov.K_false _ c c le_rfl, Kurkov.K_base, Nat.factorial_succ]
    simp
  | succ W ih =>
    intro n c hn
    have split : Kurkov.F (W + 1) n c
        = ∑ k ∈ Finset.range (2 ^ W),
            ((n.choose k % 2) * Kurkov.K (Kurkov.cons false (Kurkov.beta W k)) c (c + W + 1 + 1)
              + (n.choose (2 ^ W + k) % 2)
                * Kurkov.K (Kurkov.cons true (Kurkov.beta W k)) c (c + W + 1 + 1)) := by
      unfold Kurkov.F
      rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [Kurkov.beta_low W k hk', Kurkov.beta_high W k hk']
      rfl
    rw [split]
    rcases lt_or_ge n (2 ^ W) with h | h
    · have e : ∀ k ∈ Finset.range (2 ^ W),
          ((n.choose k % 2) * Kurkov.K (Kurkov.cons false (Kurkov.beta W k)) c (c + W + 1 + 1)
              + (n.choose (2 ^ W + k) % 2)
                * Kurkov.K (Kurkov.cons true (Kurkov.beta W k)) c (c + W + 1 + 1))
          = (c + 1) * ((n.choose k % 2) * Kurkov.K (Kurkov.beta W k) c (c + W + 1)) := by
        intro k _
        rw [Nat.choose_eq_zero_of_lt (show n < 2 ^ W + k by omega),
          Kurkov.K_false _ c (c + W + 1) (by omega)]
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.prod_range_succ,
        Nat.div_eq_of_lt h, Kurkov.wt_zero]
      have := ih n c h
      unfold Kurkov.F at this
      rw [this]
      ring
    · obtain ⟨x, rfl⟩ : ∃ x, n = 2 ^ W + x := ⟨n - 2 ^ W, by omega⟩
      have hx : x < 2 ^ W := by rw [pow_succ] at hn; omega
      have e : ∀ k ∈ Finset.range (2 ^ W),
          (((2 ^ W + x).choose k % 2) * Kurkov.K (Kurkov.cons false (Kurkov.beta W k)) c (c + W + 1 + 1)
              + ((2 ^ W + x).choose (2 ^ W + k) % 2)
                * Kurkov.K (Kurkov.cons true (Kurkov.beta W k)) c (c + W + 1 + 1))
          = (x.choose k % 2) * Kurkov.K (Kurkov.beta W k) (c + 1) (c + 1 + W + 1) := by
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have a0 : (2 ^ W + x).choose k % 2 = x.choose k % 2 := by
          have := Kurkov.choose_top W 1 0 x k hx hk'
          simpa [Nat.ModEq] using this
        have a1 : (2 ^ W + x).choose (2 ^ W + k) % 2 = x.choose k % 2 := by
          have := Kurkov.choose_top W 1 1 x k hx hk'
          simpa [Nat.ModEq] using this
        rw [a0, a1, show c + 1 + W + 1 = c + W + 1 + 1 by omega,
          ← Kurkov.K_split _ c (c + W + 1 + 1) (by omega)]
        ring
      rw [Finset.sum_congr rfl e]
      have := ih x (c + 1) hx
      unfold Kurkov.F at this
      rw [this, Finset.prod_range_succ, Kurkov.wt_shift W W x le_rfl hx, Nat.div_eq_of_lt hx,
        Kurkov.wt_zero, Nat.factorial_succ (c + 1)]
      have p : ∏ i ∈ Finset.range W, (1 + c + Kurkov.wt ((2 ^ W + x) / 2 ^ i))
          = ∏ i ∈ Finset.range W, (1 + (c + 1) + Kurkov.wt (x / 2 ^ i)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [Kurkov.wt_shift W i x (by have := Finset.mem_range.mp hi; omega) hx]
        ring
      rw [p]
      ring

theorem Kurkov.pad (k w d : ℕ) (h : k < 2 ^ w) :
    Kurkov.K (Kurkov.beta (w + d) k) 0 (w + d + 1) = Kurkov.K (Kurkov.beta w k) 0 (w + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, Kurkov.beta_low (w + d) k (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))),
      Kurkov.K_false _ 0 (w + d + 1) (by omega), ih]
    ring


theorem wishpool_solution : wishpool_target_prop := by
  intro n
  let b : ℕ → ℕ := fun k => Nat.card {p : Equiv.Perm (Fin (k.log2 + 1 + 1)) //
    ∀ j : Fin (k.log2 + 1 + 1), j < p j ↔
      j.val < k.log2 + 1 ∧ k.testBit (k.log2 + 1 - 1 - j.val) = true}
  show ∏ i ∈ Finset.range (n.log2 + 1), (1 + (Nat.digits 2 (n / 2 ^ i)).sum)
    = ∑ k ∈ Finset.range (n + 1), (n.choose k % 2) * b k
  have hn : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hb : ∀ k ≤ n, b k = Kurkov.K (Kurkov.beta (n.log2 + 1) k) 0 (n.log2 + 1 + 1) := by
    intro k hk
    have hk1 : k < 2 ^ (k.log2 + 1) := Nat.lt_log2_self
    have hl : k.log2 ≤ n.log2 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right hk
    obtain ⟨d, hd⟩ : ∃ d, n.log2 + 1 = k.log2 + 1 + d := ⟨n.log2 - k.log2, by omega⟩
    rw [hd, Kurkov.pad k (k.log2 + 1) d hk1]
    show Nat.card _ = Nat.card _
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro p
    simp [Kurkov.beta]
  have hF := Kurkov.F_eq (n.log2 + 1) n 0 hn
  have ha : ∏ i ∈ Finset.range (n.log2 + 1), (1 + (Nat.digits 2 (n / 2 ^ i)).sum) = Kurkov.F (n.log2 + 1) n 0 := by
    rw [hF]
    simp [Kurkov.wt]
  rw [ha]
  unfold Kurkov.F
  symm
  have e : ∑ k ∈ Finset.range (n + 1), (n.choose k % 2) * b k
      = ∑ k ∈ Finset.range (n + 1),
          (n.choose k % 2) * Kurkov.K (Kurkov.beta (n.log2 + 1) k) 0 (0 + (n.log2 + 1) + 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hb k (by have := Finset.mem_range.mp hk; omega), Nat.zero_add]
  rw [e]
  apply Finset.sum_subset
  · intro k hk
    have := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by omega)
  · intro k _ hk
    have : n < k := by
      have := mt Finset.mem_range.mpr hk
      omega
    rw [Nat.choose_eq_zero_of_lt this]
    simp
