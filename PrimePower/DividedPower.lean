module

/-
  PrimePower/DividedPower.lean
  Divided powers `u^{[r]}` in `SqZeroAlg R m` and characteristic-`p` identities:
  - Definition & algebraic laws of `divPow v r` (scaling, product, binomial, multinomial)
  - Characteristic-`p` binomial congruences (Lucas/Wilson, `choose` at prime powers)
  - Lemma `lem:dpid`:
    (a) `y^p = 0` for `y ∈ A_{≥1}`, and `(u^{[r]})^p = 0` for `r ≥ 1`
    (b) `u^{[p^r - 1]} = (-1)^r ∏_{a < r} (u^{[p^a]})^{p - 1}`
    (c) `(∑ γ_i u_i)^{[p^s]} ≡ ∑ γ_i^{p^s} u_i^{[p^s]} mod (u_ℓ^{[p^a]} : a < s)`
  - Characteristic-`p` identity `∑_{b < p} x^b y^{p-1-b} = (x - y)^{p - 1}`.
-/
public import AdditiveBases.SqZeroAlg
public import AdditiveBases.Nullstellensatz
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.NumberTheory.Wilson
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace AdditiveBases.PrimePower

/-! ### Section 1: Divided powers in `SqZeroAlg R m` -/

section DivPow

variable {R : Type*} [CommRing R] {m : ℕ}

lemma sqZeroAlg_isHomog_sum {ι : Type*} (s : Finset ι) (e : ℕ) (f : ι → SqZeroAlg R m)
    (hf : ∀ i ∈ s, SqZeroAlg.IsHomog e (f i)) :
    SqZeroAlg.IsHomog e (∑ i ∈ s, f i) := by
  intro S hS
  rw [SqZeroAlg.sum_coeff]
  exact Finset.sum_eq_zero fun i hi => hf i hi S hS

/-- The `r`-th divided power `u^{[r]} = ∑_{|S|=r} (∏_{a ∈ S} v_a) x_S` of a linear form
    `linForm v` inside `SqZeroAlg R m`. -/
def divPow (v : Fin m → R) (r : ℕ) : SqZeroAlg R m :=
  ⟨fun S => if S.card = r then ∏ a ∈ S, v a else 0⟩

@[simp] lemma divPow_coeff (v : Fin m → R) (r : ℕ) (S : Finset (Fin m)) :
    (divPow v r).coeff S = if S.card = r then ∏ a ∈ S, v a else 0 := rfl

@[simp] lemma divPow_zero (v : Fin m → R) : divPow v 0 = (1 : SqZeroAlg R m) := by
  ext S
  simp only [divPow_coeff, SqZeroAlg.one_coeff, Finset.card_eq_zero]
  split_ifs with hS
  · subst hS; simp
  · rfl

@[simp] lemma divPow_one (v : Fin m → R) : divPow v 1 = SqZeroAlg.linForm v := by
  ext S
  by_cases hS : S.card = 1
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hS
    simp
  · rw [divPow_coeff, ite_eq_right hS, SqZeroAlg.linForm_coeff_of_card_ne_one v hS]

lemma divPow_isHomog (v : Fin m → R) (r : ℕ) : (divPow v r).IsHomog r := by
  intro S hS
  simp [hS]

lemma divPow_eq_zero_of_lt (v : Fin m → R) {r : ℕ} (hr : m < r) : divPow v r = 0 := by
  ext S
  have hS : S.card ≤ m := (Finset.card_le_univ S).trans (by simp)
  have hne : S.card ≠ r := by omega
  simp [hne]

lemma map_divPow {S : Type*} [CommRing S] (φ : R →+* S) (v : Fin m → R) (r : ℕ) :
    SqZeroAlg.map φ (divPow v r) = divPow (fun k => φ (v k)) r := by
  ext T
  simp only [SqZeroAlg.map_coeff, divPow_coeff]
  split_ifs
  · exact map_prod φ v T
  · exact map_zero φ

lemma scaleAlg_divPow (c v : Fin m → R) (r : ℕ) :
    SqZeroAlg.scaleAlg c (divPow v r) = divPow (fun k => c k * v k) r := by
  ext T
  simp only [SqZeroAlg.scaleAlg_coeff, divPow_coeff]
  split_ifs
  · rw [← Finset.prod_mul_distrib]
  · rw [mul_zero]

lemma divPow_smul (c : R) (v : Fin m → R) (r : ℕ) :
    divPow (c • v) r = (c ^ r) • divPow v r := by
  ext T
  simp only [divPow_coeff, SqZeroAlg.smul_coeff, Pi.smul_apply, smul_eq_mul]
  split_ifs with hT
  · rw [Finset.prod_mul_distrib, Finset.prod_const, hT]
  · rw [mul_zero]

/-- Divided-power multiplication law: `u^{[r]} * u^{[s]} = C(r + s, r) • u^{[r + s]}`. -/
lemma divPow_mul (v : Fin m → R) (r s : ℕ) :
    divPow v r * divPow v s = ((r + s).choose r : R) • divPow v (r + s) := by
  ext T
  simp only [SqZeroAlg.mul_coeff, SqZeroAlg.smul_coeff, divPow_coeff]
  by_cases hT : T.card = r + s
  · rw [ite_eq_left hT]
    have hsplit : T.powersetCard r ⊆ T.powerset := fun I hI =>
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hI).1
    have hsum_eq :
        ∑ I ∈ T.powerset,
          (if I.card = r then ∏ a ∈ I, v a else 0) *
            (if (T \ I).card = s then ∏ a ∈ T \ I, v a else 0) =
        ∑ I ∈ T.powersetCard r, ∏ a ∈ T, v a := by
      rw [← Finset.sum_subset hsplit]
      · refine Finset.sum_congr rfl fun I hI => ?_
        have hIsub : I ⊆ T := (Finset.mem_powersetCard.mp hI).1
        have hIcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
        have hsdiff : (T \ I).card = s := by
          have hc := Finset.card_sdiff_add_card_eq_card hIsub
          omega
        rw [ite_eq_left hIcard, ite_eq_left hsdiff, mul_comm (∏ a ∈ I, v a),
            Finset.prod_sdiff hIsub]
      · intro I hI hnot
        by_cases hIcard : I.card = r
        · exfalso; exact hnot (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hI, hIcard⟩)
        · rw [ite_eq_right hIcard, zero_mul]
    rw [hsum_eq, Finset.sum_const, Finset.card_powersetCard, hT, nsmul_eq_mul]
  · rw [ite_eq_right hT, mul_zero]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hIsub : I ⊆ T := Finset.mem_powerset.mp hI
    have hc := Finset.card_sdiff_add_card_eq_card hIsub
    by_cases hIcard : I.card = r
    · have hne : (T \ I).card ≠ s := by omega
      rw [ite_eq_right hne, mul_zero]
    · rw [ite_eq_right hIcard, zero_mul]

/-- Divided-power addition law: `(u + v)^{[r]} = ∑_{a ≤ r} u^{[a]} v^{[r - a]}`. -/
lemma divPow_add (u v : Fin m → R) (r : ℕ) :
    divPow (u + v) r = ∑ a ∈ Finset.range (r + 1), divPow u a * divPow v (r - a) := by
  ext T
  rw [SqZeroAlg.sum_coeff]
  simp only [divPow_coeff, SqZeroAlg.mul_coeff, Pi.add_apply]
  by_cases hT : T.card = r
  · rw [ite_eq_left hT, Finset.prod_add]
    have hswap :
        ∑ a ∈ Finset.range (r + 1), ∑ I ∈ T.powerset,
          (if I.card = a then ∏ k ∈ I, u k else 0) *
            (if (T \ I).card = r - a then ∏ k ∈ T \ I, v k else 0) =
        ∑ I ∈ T.powerset, ∑ a ∈ Finset.range (r + 1),
          (if I.card = a then ∏ k ∈ I, u k else 0) *
            (if (T \ I).card = r - a then ∏ k ∈ T \ I, v k else 0) :=
      Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hIsub : I ⊆ T := Finset.mem_powerset.mp hI
    have hc := Finset.card_sdiff_add_card_eq_card hIsub
    have hmem : I.card ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single I.card]
    · have hsdiff : (T \ I).card = r - I.card := by omega
      rw [ite_eq_left rfl, ite_eq_left hsdiff]
    · intro a _ hane
      rw [ite_eq_right hane.symm, zero_mul]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hT]
    symm
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun I hI => ?_
    have ha_le : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hIsub : I ⊆ T := Finset.mem_powerset.mp hI
    have hc := Finset.card_sdiff_add_card_eq_card hIsub
    by_cases hIa : I.card = a
    · by_cases hIc : (T \ I).card = r - a
      · omega
      · rw [ite_eq_right hIc, mul_zero]
    · rw [ite_eq_right hIa, zero_mul]

/-- General finite-sum divided-power formula over `Fin d`. -/
lemma divPow_sum :
    ∀ (d : ℕ) (f : Fin d → Fin m → R) (r : ℕ),
      divPow (∑ i : Fin d, f i) r =
        ∑ b ∈ (Finset.univ : Finset (Fin d → Fin (r + 1))).filter
            (fun b => ∑ i : Fin d, (b i).1 = r),
          ∏ i : Fin d, divPow (f i) (b i).1
  | 0, f, r => by
      have h0 : (∑ i : Fin 0, f i) = 0 := by simp
      rw [h0]
      by_cases hr : r = 0
      · subst hr
        have hzero : divPow (0 : Fin m → R) 0 = 1 := divPow_zero _
        rw [hzero]
        have huniv : ((Finset.univ : Finset (Fin 0 → Fin 1)).filter
            (fun b => ∑ i : Fin 0, (b i).1 = 0)) = {fun i => i.elim0} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro _; ext i; exact i.elim0
          · intro _; simp
        rw [huniv, Finset.sum_singleton, Finset.prod_eq_one]
        intro i; exact i.elim0
      · have hzero : divPow (0 : Fin m → R) r = 0 := by
          ext T
          simp only [divPow_coeff, SqZeroAlg.zero_coeff]
          split_ifs with hT
          · obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
            exact Finset.prod_eq_zero hk rfl
          · rfl
        rw [hzero]
        have hemp : ((Finset.univ : Finset (Fin 0 → Fin (r + 1))).filter
            (fun b => ∑ i : Fin 0, (b i).1 = r)) = ∅ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          simpa using Ne.symm hr
        rw [hemp, Finset.sum_empty]
  | d + 1, f, r => by
      rw [Fin.sum_univ_castSucc, divPow_add]
      have ih := fun a => divPow_sum d (fun i => f i.castSucc) a
      let filt : ℕ → Finset (Fin d → Fin (r + 1)) := fun a =>
        (Finset.univ : Finset (Fin d → Fin (r + 1))).filter
          (fun b' => ∑ i : Fin d, (b' i).1 = a)
      let snocFin : (Fin d → Fin (r + 1)) → Fin (r + 1) → (Fin (d + 1) → Fin (r + 1)) :=
        fun b' x i => if h : (i : ℕ) < d then b' ⟨i.1, h⟩ else x
      have hrewrite :
          ∑ a ∈ Finset.range (r + 1),
            divPow (∑ i : Fin d, f i.castSucc) a * divPow (f (Fin.last d)) (r - a) =
          ∑ a ∈ Finset.range (r + 1),
            ∑ b' ∈ filt a,
              (∏ i : Fin d, divPow (f i.castSucc) (b' i).1) *
                divPow (f (Fin.last d)) (r - a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_le : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [ih a, Finset.sum_mul]
        refine Finset.sum_nbij'
          (fun b' i => ⟨(b' i).1, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp (b' i).2) ha_le)⟩)
          (fun b' i => ⟨min (b' i).1 a, Nat.lt_succ_of_le (min_le_right _ _)⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro b' hb'
          rcases Finset.mem_filter.mp hb' with ⟨_, hsum⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩
        · intro b' hb'
          rcases Finset.mem_filter.mp hb' with ⟨_, hsum⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
          have hle : (b' i).1 ≤ ∑ j : Fin d, (b' j).1 :=
            Finset.single_le_sum (f := fun j => (b' j).1) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
          exact min_eq_left (by omega)
        · intro b' _
          ext i
          exact min_eq_left (Nat.lt_succ_iff.mp (b' i).2)
        · intro b' hb'
          rcases Finset.mem_filter.mp hb' with ⟨_, hsum⟩
          ext i
          have hle : (b' i).1 ≤ ∑ j : Fin d, (b' j).1 :=
            Finset.single_le_sum (f := fun j => (b' j).1) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
          exact min_eq_left (by omega : (b' i).1 ≤ a)
        · intro b' _; rfl
      rw [hrewrite, Finset.sum_sigma' (Finset.range (r + 1)) filt
          (fun a b' => (∏ i : Fin d, divPow (f i.castSucc) (b' i).1) *
            divPow (f (Fin.last d)) (r - a))]
      refine Finset.sum_nbij'
        (fun p => snocFin p.2 ⟨r - p.1, Nat.lt_succ_of_le (Nat.sub_le r p.1)⟩)
        (fun b => ⟨∑ i : Fin d, (b i.castSucc).1, fun i => b i.castSucc⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨a, b'⟩ hp
        simp only [filt, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp ⊢
        rw [Fin.sum_univ_castSucc]
        have hcast : ∑ i : Fin d, (snocFin b' ⟨r - a, by omega⟩ i.castSucc).1 =
            ∑ i : Fin d, (b' i).1 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [snocFin, i.2]
        have hlast : (snocFin b' ⟨r - a, by omega⟩ (Fin.last d)).1 = r - a := by
          simp [snocFin]
        rw [hcast, hp.2, hlast]
        omega
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨_, hsum⟩
        rw [Fin.sum_univ_castSucc] at hsum
        have ha_le : ∑ i : Fin d, (b i.castSucc).1 ≤ r := by omega
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ha_le),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · rintro ⟨a, b'⟩ hp
        simp only [filt, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp
        have h1 : ∑ i : Fin d, (snocFin b' ⟨r - a, Nat.lt_succ_of_le (Nat.sub_le r a)⟩ i.castSucc).1 = a := by
          have hcast : ∑ i : Fin d, (snocFin b' ⟨r - a, Nat.lt_succ_of_le (Nat.sub_le r a)⟩ i.castSucc).1 =
              ∑ i : Fin d, (b' i).1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [snocFin, i.2]
          rw [hcast, hp.2]
        refine Sigma.ext h1 ?_
        exact heq_of_eq (funext fun i => by simp [snocFin, i.2])
      · intro b hb
        rcases Finset.mem_filter.mp hb with ⟨_, hsum⟩
        rw [Fin.sum_univ_castSucc] at hsum
        ext i
        induction i using Fin.lastCases with
        | last => simp [snocFin]; omega
        | cast j => simp [snocFin, j.2]
      · rintro ⟨a, b'⟩ hp
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          simp [snocFin, i.2]
        · simp [snocFin]

lemma divPow_pow_succ_eq_coeff (v : Fin m → R) (q : ℕ) :
    ∀ k : ℕ, (divPow v q) ^ k =
      (∏ j ∈ Finset.range k, (((j + 1) * q).choose q : R)) • divPow v (k * q)
  | 0 => by simp
  | k + 1 => by
      have hcomm : k * q + q = (k + 1) * q := by ring
      rw [pow_succ, divPow_pow_succ_eq_coeff v q k, Algebra.smul_mul_assoc, divPow_mul,
          smul_smul, Finset.prod_range_succ, Nat.choose_symm_add, hcomm]

end DivPow

/-! ### Section 2: Characteristic-`p` binomial congruences & Lemma `lem:dpid` -/

section CharPIdentities

lemma poly_coeff_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ b ∈ s, f b).coeff k = ∑ b ∈ s, (f b).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

lemma natCast_eq_natCast_of_zmod {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    {a b : ℕ} (h : (a : ZMod p) = (b : ZMod p)) : (a : R) = (b : R) := by
  rw [ZMod.natCast_eq_natCast_iff] at h
  exact (CharP.natCast_eq_natCast R p).mpr h

/-- In `Polynomial (ZMod p)`, `(1 + X) ^ (p ^ e) = 1 + X ^ (p ^ e)`. -/
lemma poly_one_add_X_pow_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((1 : Polynomial (ZMod p)) + Polynomial.X) ^ (p ^ e) =
      1 + Polynomial.X ^ (p ^ e) := by
  have : Fact p.Prime := ⟨hp⟩
  induction e with
  | zero => simp
  | succ e ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char, one_pow, ← pow_mul, ← pow_succ]

lemma poly_one_add_X_pow_choose_coeff {p : ℕ} (n k : ℕ) :
    (((1 : Polynomial (ZMod p)) + Polynomial.X) ^ n).coeff k =
      ((n.choose k : ℕ) : ZMod p) := by
  rw [add_comm (1 : Polynomial (ZMod p)) Polynomial.X, add_pow, poly_coeff_sum]
  simp only [one_pow, mul_one]
  have hterm : ∀ b : ℕ,
      (Polynomial.X ^ b * ((n.choose b : ℕ) : Polynomial (ZMod p))).coeff k =
        if b = k then ((n.choose b : ℕ) : ZMod p) else 0 := by
    intro b
    have h1 : Polynomial.X ^ b * ((n.choose b : ℕ) : Polynomial (ZMod p)) =
        Polynomial.C ((n.choose b : ℕ) : ZMod p) * Polynomial.X ^ b := by
      rw [Polynomial.C_eq_natCast, mul_comm]
    rw [h1, Polynomial.coeff_C_mul_X_pow]
    by_cases h : b = k
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne; exact ite_eq_right hne
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · have hsum0 : ∑ b ∈ Finset.range (n + 1),
        (if b = k then ((n.choose b : ℕ) : ZMod p) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hblt : b < n + 1 := Finset.mem_range.mp hb
      exact ite_eq_right (by omega)
    rw [hsum0, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

lemma poly_one_add_X_pow_k_coeff {p : ℕ} (q d k : ℕ) :
    ((1 + Polynomial.X ^ d : Polynomial (ZMod p)) ^ q).coeff k =
      ∑ b ∈ Finset.range (q + 1),
        if d * b = k then ((q.choose b : ℕ) : ZMod p) else 0 := by
  rw [add_comm (1 : Polynomial (ZMod p)) (Polynomial.X ^ d), add_pow, poly_coeff_sum]
  simp only [one_pow, mul_one]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ((Polynomial.X ^ d) ^ b * ((q.choose b : ℕ) : Polynomial (ZMod p))) =
      Polynomial.C ((q.choose b : ℕ) : ZMod p) * Polynomial.X ^ (d * b) := by
    rw [Polynomial.C_eq_natCast, pow_mul, mul_comm]
  rw [h1, Polynomial.coeff_C_mul_X_pow]
  by_cases h : d * b = k
  · simp [h]
  · simp [h, Ne.symm h]

lemma choose_mul_prime_pow_cast {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (j e : ℕ) :
    (((j * p ^ e).choose (p ^ e) : ℕ) : R) = (j : R) := by
  have hpoly : ((1 : Polynomial (ZMod p)) + Polynomial.X) ^ (j * p ^ e) =
      (1 + Polynomial.X ^ (p ^ e)) ^ j := by
    rw [mul_comm, pow_mul, poly_one_add_X_pow_prime_pow hp e]
  have hcoeff := congrArg (fun f : Polynomial (ZMod p) => f.coeff (p ^ e)) hpoly
  rw [poly_one_add_X_pow_choose_coeff, poly_one_add_X_pow_k_coeff] at hcoeff
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hrhs : ∑ b ∈ Finset.range (j + 1),
      (if p ^ e * b = p ^ e then ((j.choose b : ℕ) : ZMod p) else 0) = (j : ZMod p) := by
    cases j with
    | zero =>
      rw [Finset.sum_range_one, mul_zero, Nat.cast_zero, ite_eq_right hpe_pos.ne]
    | succ j' =>
      rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb1
        have hmul : p ^ e * b ≠ p ^ e := fun heq =>
          hb1 (Nat.eq_of_mul_eq_mul_left hpe_pos (by simpa using heq))
        simp [hmul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hrhs] at hcoeff
  exact natCast_eq_natCast_of_zmod hcoeff

lemma choose_prime_pow_sub_one_eq_neg_one_pow {p : ℕ} (hp : p.Prime) {r k : ℕ}
    (_hr : 1 ≤ r) (hk : k < p ^ r) :
    (((p ^ r - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hgeom : ((1 : Polynomial (ZMod p)) + Polynomial.X) *
      (∑ j ∈ Finset.range (p ^ r), (-Polynomial.X) ^ j) =
      1 - (-Polynomial.X) ^ (p ^ r) := by
    have h1 := geom_sum_mul (R := Polynomial (ZMod p)) (-Polynomial.X) (p ^ r)
    calc ((1 : Polynomial (ZMod p)) + Polynomial.X) *
          (∑ j ∈ Finset.range (p ^ r), (-Polynomial.X) ^ j)
        = -((∑ j ∈ Finset.range (p ^ r), (-Polynomial.X) ^ j) * (-Polynomial.X - 1)) := by ring
      _ = -((-Polynomial.X) ^ (p ^ r) - 1) := by rw [h1]
      _ = 1 - (-Polynomial.X) ^ (p ^ r) := by ring
  have hrhs : (1 : Polynomial (ZMod p)) - (-Polynomial.X) ^ (p ^ r) =
      1 + Polynomial.X ^ (p ^ r) := by
    by_cases hp2 : p = 2
    · subst hp2
      have hneg1 : (-1 : ZMod 2) = 1 := rfl
      have hnegX : (-Polynomial.X : Polynomial (ZMod 2)) = Polynomial.X := by
        rw [neg_eq_neg_one_mul, ← Polynomial.C_1, ← Polynomial.C_neg, hneg1, Polynomial.C_1, one_mul]
      rw [hnegX, sub_eq_add_neg]
      have hnegP : -(Polynomial.X ^ (2 ^ r) : Polynomial (ZMod 2)) = Polynomial.X ^ (2 ^ r) := by
        rw [neg_eq_neg_one_mul, ← Polynomial.C_1, ← Polynomial.C_neg, hneg1, Polynomial.C_1, one_mul]
      rw [hnegP]
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hpr_odd : Odd (p ^ r) := hp_odd.pow
      rw [hpr_odd.neg_pow, sub_neg_eq_add]
  have h1X : (1 : Polynomial (ZMod p)) + Polynomial.X ≠ 0 := by
    intro h
    have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff 1) h
    simp [Polynomial.coeff_one] at hc
  have hmul : ((1 : Polynomial (ZMod p)) + Polynomial.X) *
      ((1 : Polynomial (ZMod p)) + Polynomial.X) ^ (p ^ r - 1) =
      ((1 : Polynomial (ZMod p)) + Polynomial.X) *
        (∑ j ∈ Finset.range (p ^ r), (-Polynomial.X) ^ j) := by
    have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    rw [← pow_succ', Nat.sub_add_cancel hpr_pos, poly_one_add_X_pow_prime_pow hp r,
        hgeom, hrhs]
  have hpow_eq : ((1 : Polynomial (ZMod p)) + Polynomial.X) ^ (p ^ r - 1) =
      ∑ j ∈ Finset.range (p ^ r), (-Polynomial.X) ^ j :=
    mul_left_cancel₀ h1X hmul
  have hcoeff := congrArg (fun f : Polynomial (ZMod p) => f.coeff k) hpow_eq
  rw [poly_one_add_X_pow_choose_coeff, poly_coeff_sum, Finset.sum_eq_single k] at hcoeff
  · have hnegX : (-Polynomial.X : Polynomial (ZMod p)) ^ k =
        Polynomial.C ((-1 : ZMod p) ^ k) * Polynomial.X ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
    rw [hnegX, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl] at hcoeff
    exact hcoeff
  · intro b _ hne
    have hnegX : (-Polynomial.X : Polynomial (ZMod p)) ^ b =
        Polynomial.C ((-1 : ZMod p) ^ b) * Polynomial.X ^ b := by
      rw [neg_eq_neg_one_mul, mul_pow, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
    rw [hnegX, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne.symm]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hk) hnot

lemma choose_prime_pow_sub_one_cast {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) {r : ℕ} (hr : 1 ≤ r) :
    (((p ^ r - 1).choose (p ^ (r - 1) - 1) : ℕ) : R) = 1 := by
  let m₀ : ℕ := p ^ (r - 1) - 1
  have hm₀_lt : m₀ < p ^ r := by
    have h1 : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow (r - 1) p hp.pos
    omega
  have hz := choose_prime_pow_sub_one_eq_neg_one_pow hp hr hm₀_lt
  have hm₀_sign : (-1 : ZMod p) ^ m₀ = 1 := by
    by_cases hp2 : p = 2
    · subst hp2
      have hneg : (-1 : ZMod 2) = 1 := rfl
      rw [hneg, one_pow]
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      have hpr1_odd : Odd (p ^ (r - 1)) := hp_odd.pow
      have hm₀_even : Even m₀ := by
        rcases hpr1_odd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        dsimp only [m₀]
        omega
      exact hm₀_even.neg_one_pow
  rw [hm₀_sign] at hz
  simpa using natCast_eq_natCast_of_zmod (R := R)
    (show ((p ^ r - 1).choose m₀ : ZMod p) = ((1 : ℕ) : ZMod p) by simpa using hz)

lemma choose_add_prime_pow_cast {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (i r : ℕ) :
    (((i + p ^ r).choose (p ^ r) : ℕ) : R) = ((i / p ^ r + 1 : ℕ) : R) := by
  let q := i / p ^ r
  let rem := i % p ^ r
  have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
  have hrem_lt : rem < p ^ r := Nat.mod_lt i hpr_pos
  have hi_eq : i + p ^ r = (q + 1) * p ^ r + rem := by
    calc i + p ^ r = (p ^ r * q + rem) + p ^ r := by rw [Nat.div_add_mod i (p ^ r)]
      _ = (q + 1) * p ^ r + rem := by ring
  have hpoly : ((1 : Polynomial (ZMod p)) + Polynomial.X) ^ (i + p ^ r) =
      (1 + Polynomial.X ^ (p ^ r)) ^ (q + 1) * (1 + Polynomial.X) ^ rem := by
    rw [hi_eq, pow_add, mul_comm (q + 1) (p ^ r), pow_mul, poly_one_add_X_pow_prime_pow hp r]
  have hcoeff := congrArg (fun f : Polynomial (ZMod p) => f.coeff (p ^ r)) hpoly
  rw [poly_one_add_X_pow_choose_coeff, Polynomial.coeff_mul] at hcoeff
  have hsum :
      ∑ x ∈ Finset.antidiagonal (p ^ r),
        ((1 + Polynomial.X ^ (p ^ r) : Polynomial (ZMod p)) ^ (q + 1)).coeff x.1 *
          ((1 + Polynomial.X : Polynomial (ZMod p)) ^ rem).coeff x.2 =
      ((q + 1 : ℕ) : ZMod p) := by
    rw [Finset.sum_eq_single (p ^ r, 0)]
    · rw [poly_one_add_X_pow_k_coeff, Finset.sum_eq_single 1]
      · simp [poly_one_add_X_pow_choose_coeff]
      · intro b _ hb1
        have hmul : p ^ r * b ≠ p ^ r := fun heq =>
          hb1 (Nat.eq_of_mul_eq_mul_left hpr_pos (by simpa using heq))
        simp [hmul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (show 1 < q + 2 from Nat.succ_lt_succ (Nat.zero_lt_succ q))) hnot
    · rintro ⟨a, b⟩ hab hne
      have hab_sum : a + b = p ^ r := Finset.mem_antidiagonal.mp hab
      by_cases ha0 : a = 0
      · subst ha0
        have hb_eq : b = p ^ r := by omega
        have hb_gt : rem < b := by rw [hb_eq]; exact hrem_lt
        rw [poly_one_add_X_pow_choose_coeff, Nat.choose_eq_zero_of_lt hb_gt, Nat.cast_zero, mul_zero]
      · have ha_ne : a ≠ p ^ r := fun h => hne (by ext; exact h; omega)
        have ha_lt : a < p ^ r := by omega
        rw [poly_one_add_X_pow_k_coeff]
        have hzero : ∑ c ∈ Finset.range (q + 2),
            (if p ^ r * c = a then (((q + 1).choose c : ℕ) : ZMod p) else 0) = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          have hne_mul : p ^ r * c ≠ a := by
            rcases c with _ | _ | c
            · simp [Ne.symm ha0]
            · simpa using ha_ne.symm
            · have hle1 : 2 ≤ c + 2 := Nat.le_add_left 2 c
              have hle2 : p ^ r * 2 ≤ p ^ r * (c + 2) := Nat.mul_le_mul_left (p ^ r) hle1
              have hlt2 : a < p ^ r * 2 := lt_of_lt_of_le ha_lt (Nat.le_mul_of_pos_right (p ^ r) (by decide))
              exact ne_of_gt (lt_of_lt_of_le hlt2 hle2)
          exact ite_eq_right hne_mul
        rw [hzero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero (p ^ r))) hnot
  rw [hsum] at hcoeff
  exact natCast_eq_natCast_of_zmod hcoeff

lemma exists_prime_pow_choose_ne_zero {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) :
    ∀ s : ℕ, ∀ b : ℕ, 0 < b → b < p ^ s →
      ∃ a : Fin s, p ^ a.1 ≤ b ∧ (((b.choose (p ^ a.1) : ℕ) : K) ≠ 0)
  | 0, b, hb0, hbs => by simp at hbs; omega
  | s + 1, b, hb0, hbs => by
      by_cases hmod : b % p = 0
      · obtain ⟨b', rfl⟩ : ∃ b', b = p * b' := ⟨b / p, by have := Nat.div_add_mod b p; omega⟩
        have hb'_pos : 0 < b' := Nat.pos_of_mul_pos_left hb0
        have hb'_lt : b' < p ^ s := by
          have : p * b' < p * p ^ s := by simpa [pow_succ'] using hbs
          exact Nat.lt_of_mul_lt_mul_left this
        obtain ⟨a', ha'_le, ha'_ne⟩ := exists_prime_pow_choose_ne_zero (K := K) hp s b' hb'_pos hb'_lt
        refine ⟨a'.succ, by rw [Fin.val_succ, pow_succ']; exact Nat.mul_le_mul_left p ha'_le, ?_⟩
        have : Fact p.Prime := ⟨hp⟩
        have hpoly : ((1 : Polynomial (ZMod p)) + Polynomial.X) ^ (p * b') =
            ((1 : Polynomial (ZMod p)) + Polynomial.X ^ p) ^ b' := by
          rw [pow_mul, add_pow_char, one_pow]
        have hcoeff := congrArg
          (fun f : Polynomial (ZMod p) => f.coeff (p ^ (a'.1 + 1))) hpoly
        rw [poly_one_add_X_pow_choose_coeff, poly_one_add_X_pow_k_coeff,
            Finset.sum_eq_single (p ^ a'.1)] at hcoeff
        · have hnz : ((b'.choose (p ^ a'.1) : ℕ) : ZMod p) ≠ 0 := by
            intro hz
            apply ha'_ne
            have h0 : ((b'.choose (p ^ a'.1) : ℕ) : K) = (0 : ℕ) :=
              natCast_eq_natCast_of_zmod (R := K) (by simpa using hz)
            simpa using h0
          rw [ite_eq_left (by rw [pow_succ'])] at hcoeff
          intro h0
          apply hnz
          have h0' : (((p * b').choose (p ^ (a'.succ : ℕ)) : ℕ) : ZMod p) = 0 := by
            exact (CharP.cast_eq_zero_iff (ZMod p) p _).mpr ((CharP.cast_eq_zero_iff K p _).mp h0)
          rw [Fin.val_succ] at h0'
          rw [hcoeff] at h0'
          exact h0'
        · intro c _ hc
          have hmul : p * c ≠ p ^ (a'.1 + 1) := by
            rw [pow_succ']
            intro heq
            exact hc (Nat.eq_of_mul_eq_mul_left hp.pos heq)
          exact ite_eq_right hmul
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha'_le)) hnot
      · refine ⟨⟨0, Nat.zero_lt_succ s⟩, by simpa using Nat.succ_le_of_lt hb0, ?_⟩
        simpa [Nat.choose_one_right, CharP.cast_eq_zero_iff K p, Nat.dvd_iff_mod_eq_zero] using hmod

/-- Lemma `lem:dpid`(a): every element of `SqZeroAlg` with zero constant term satisfies `y ^ p = 0`. -/
lemma pow_char_eq_zero_of_coeff_empty_eq_zero {R : Type*} [CommRing R] {m p : ℕ}
    [CharP R p] (hp : p.Prime) {y : SqZeroAlg R m} (hy : y.coeff ∅ = 0) :
    y ^ p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CharP (SqZeroAlg R m) p := ⟨fun k => by
    constructor
    · intro hk
      have hk0 : (k : R) = 0 := by
        have h := congrArg (fun a : SqZeroAlg R m => a.coeff ∅) hk
        have h1 : ((k : ℕ) : SqZeroAlg R m) = (k : R) • (1 : SqZeroAlg R m) := by
          rw [Algebra.smul_def, map_natCast, mul_one]
        rw [h1, SqZeroAlg.smul_coeff, SqZeroAlg.one_coeff, ite_eq_left rfl, mul_one] at h
        exact h
      exact (CharP.cast_eq_zero_iff R p k).mp hk0
    · intro hpk
      ext S
      have h1 : ((k : ℕ) : SqZeroAlg R m) = (k : R) • (1 : SqZeroAlg R m) := by
        rw [Algebra.smul_def, map_natCast, mul_one]
      rw [h1, SqZeroAlg.smul_coeff, (CharP.cast_eq_zero_iff R p k).mpr hpk, zero_mul,
          SqZeroAlg.zero_coeff]⟩
  have hy_sum : y = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.Nonempty),
      y.coeff S • SqZeroAlg.monom S := by
    ext T
    rw [SqZeroAlg.sum_coeff]
    by_cases hT : T = ∅
    · subst hT
      simp only [hy, SqZeroAlg.smul_coeff, SqZeroAlg.monom_coeff]
      symm
      refine Finset.sum_eq_zero fun S hS => ?_
      have hne : (∅ : Finset (Fin m)) ≠ S :=
        (Finset.Nonempty.ne_empty (Finset.mem_filter.mp hS).2).symm
      simp [hne]
    · have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
      rw [Finset.sum_eq_single T]
      · simp
      · intro S _ hST; simp [hST.symm]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hne⟩) hnot
  rw [hy_sum, sum_pow_char]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hne : S.Nonempty := (Finset.mem_filter.mp hS).2
  rw [smul_pow]
  have hmpow : (SqZeroAlg.monom S : SqZeroAlg R m) ^ p = 0 := by
    have h2 : p = (p - 2) + 2 := by have := hp.two_le; omega
    rw [h2, pow_add, pow_two, SqZeroAlg.monom_mul_monom,
        ite_eq_right (Finset.not_disjoint_iff.mpr (by obtain ⟨a, ha⟩ := hne; exact ⟨a, ha, ha⟩)),
        mul_zero]
  rw [hmpow, smul_zero]

/-- Lemma `lem:dpid`(a) specialized to `divPow v r` (`r ≥ 1`). -/
lemma divPow_pow_char_eq_zero {R : Type*} [CommRing R] {m p : ℕ}
    [CharP R p] (hp : p.Prime) (v : Fin m → R) {r : ℕ} (hr : 1 ≤ r) :
    (divPow v r) ^ p = 0 :=
  pow_char_eq_zero_of_coeff_empty_eq_zero hp (by
    rw [divPow_coeff, Finset.card_empty, ite_eq_right (by omega)])

lemma divPow_prime_pow_pow_sub_one {R : Type*} [CommRing R] {m p : ℕ}
    [CharP R p] (hp : p.Prime) (v : Fin m → R) (e : ℕ) :
    (divPow v (p ^ e)) ^ (p - 1) = (-1 : R) • divPow v ((p - 1) * p ^ e) := by
  rw [divPow_pow_succ_eq_coeff v (p ^ e) (p - 1)]
  congr 1
  have hprod_eq :
      (∏ j ∈ Finset.range (p - 1), (((j + 1) * p ^ e).choose (p ^ e) : R)) =
      (((p - 1).factorial : ℕ) : R) := by
    have hterm : ∀ j ∈ Finset.range (p - 1),
        (((j + 1) * p ^ e).choose (p ^ e) : R) = ((j + 1 : ℕ) : R) :=
      fun j _ => choose_mul_prime_pow_cast hp (j + 1) e
    rw [Finset.prod_congr rfl hterm]
    clear hterm
    have hfac : ∀ n : ℕ, (∏ j ∈ Finset.range n, (j + 1 : ℕ)) = n.factorial := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
    rw [← hfac (p - 1), Nat.cast_prod]
  rw [hprod_eq]
  have : Fact p.Prime := ⟨hp⟩
  have hw := ZMod.wilsons_lemma p
  have hneg : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, ZMod.natCast_self, zero_sub]
  rw [hneg] at hw
  have hR := natCast_eq_natCast_of_zmod (R := R) hw
  have hnegR : (-1 : R) = ((p - 1 : ℕ) : R) := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, CharP.cast_eq_zero R p, zero_sub]
  rw [hR, ← hnegR]

/-- Lemma `lem:dpid`(b) one-step recurrence: `u^{[p^{r+1}-1]} = -(u^{[p^r - 1]} * (u^{[p^r]})^{p-1})`. -/
lemma divPow_prime_pow_sub_one_succ {R : Type*} [CommRing R] {m p : ℕ}
    [CharP R p] (hp : p.Prime) (v : Fin m → R) (r : ℕ) :
    divPow v (p ^ (r + 1) - 1) =
      -(divPow v (p ^ r - 1) * (divPow v (p ^ r)) ^ (p - 1)) := by
  rw [divPow_prime_pow_pow_sub_one hp v r, Algebra.mul_smul_comm, divPow_mul]
  have hpr : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have hsum : (p ^ r - 1) + (p - 1) * p ^ r = p ^ (r + 1) - 1 := by
    zify [hpr, hp.one_le, show 1 ≤ p ^ (r + 1) from Nat.one_le_pow (r + 1) p hp.pos]
    rw [pow_succ']
    ring
  rw [hsum, smul_smul, neg_one_mul]
  have hch : (((p ^ (r + 1) - 1).choose (p ^ r - 1) : ℕ) : R) = 1 :=
    choose_prime_pow_sub_one_cast hp (Nat.succ_pos r)
  rw [hch, neg_smul, one_smul, neg_neg]

/-- Lemma `lem:dpid`(b): `u^{[p^r - 1]} = (-1)^r ∏_{a < r} (u^{[p^a]})^{p - 1}`. -/
lemma divPow_prime_pow_sub_one_eq_prod {R : Type*} [CommRing R] {m p : ℕ}
    [CharP R p] (hp : p.Prime) (v : Fin m → R) :
    ∀ r : ℕ, divPow v (p ^ r - 1) =
      (-1 : R) ^ r • ∏ a ∈ Finset.range r, (divPow v (p ^ a)) ^ (p - 1)
  | 0 => by simp
  | r + 1 => by
      rw [divPow_prime_pow_sub_one_succ hp v r, divPow_prime_pow_sub_one_eq_prod hp v r,
          Finset.prod_range_succ, pow_succ, smul_mul_assoc, ← neg_smul, ← mul_neg_one ((-1 : R) ^ r)]

/-- Lemma `lem:dpid`(c): multinomial congruence for `(∑ γ_i u_i)^{[p^s]}`. -/
lemma divPow_linearComb_sub_mem {K : Type*} [Field K] {m p : ℕ}
    [CharP K p] (hp : p.Prime) {d : ℕ}
    (u : Fin d → Fin m → K) (γ : Fin d → K) (s : ℕ) :
    ∃ w : Fin d → Fin s → SqZeroAlg K m,
      (∀ ℓ a, (w ℓ a).IsHomog (p ^ s - p ^ a.1)) ∧
      divPow (∑ i : Fin d, γ i • u i) (p ^ s) -
          ∑ i : Fin d, (γ i ^ (p ^ s)) • divPow (u i) (p ^ s) =
        ∑ ℓ : Fin d, ∑ a : Fin s, divPow (u ℓ) (p ^ a.1) * w ℓ a := by
  rw [divPow_sum]
  let B := (Finset.univ : Finset (Fin d → Fin (p ^ s + 1))).filter
    (fun b => ∑ i : Fin d, (b i).1 = p ^ s)
  let B_pure := B.filter fun b => ∃ i : Fin d, (b i).1 = p ^ s
  let B_mix := B.filter fun b => ∀ i : Fin d, (b i).1 < p ^ s
  have hpart : B = B_pure ∪ B_mix := by
    ext b
    simp only [B_pure, B_mix, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      by_cases hex : ∃ i : Fin d, (b i).1 = p ^ s
      · exact Or.inl ⟨hb, hex⟩
      · refine Or.inr ⟨hb, fun i => ?_⟩
        have hle : (b i).1 ≤ p ^ s := Nat.lt_succ_iff.mp (b i).2
        have hne : (b i).1 ≠ p ^ s := fun h => hex ⟨i, h⟩
        omega
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hdisj : Disjoint B_pure B_mix := by
    rw [Finset.disjoint_left]
    rintro b hbp hbm
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hbp).2
    have hlt := (Finset.mem_filter.mp hbm).2 i
    omega
  have hpure_eq :
      ∑ b ∈ B_pure, (∏ i : Fin d, divPow (γ i • u i) (b i).1) =
        ∑ i : Fin d, (γ i ^ (p ^ s)) • divPow (u i) (p ^ s) := by
    let pureMap : Fin d → (Fin d → Fin (p ^ s + 1)) := fun i j =>
      if j = i then ⟨p ^ s, Nat.lt_succ_self _⟩ else 0
    have hinj : Function.Injective pureMap := by
      intro i₁ i₂ h
      by_contra hne
      have hi := congrArg (fun f : Fin d → Fin (p ^ s + 1) => (f i₁).1) h
      have hpos : 0 < p ^ s := pow_pos hp.pos s
      simp only [pureMap, ite_true, ite_eq_right hne] at hi
      change p ^ s = 0 at hi
      omega
    have hBpure : B_pure = Finset.univ.image pureMap := by
      ext b
      simp only [B_pure, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hsum, i, hi⟩
        refine ⟨i, funext fun j => ?_⟩
        by_cases hji : j = i
        · subst hji; ext; simp [pureMap, hi]
        · have hj0 : (b j).1 = 0 := by
            have hle : (b i).1 + (b j).1 ≤ ∑ k : Fin d, (b k).1 :=
              Finset.add_le_sum (f := fun k => (b k).1) (fun _ _ => Nat.zero_le _)
                (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
            omega
          ext; simp [pureMap, hji, hj0]
      · rintro ⟨i, rfl⟩
        refine ⟨?_, i, by simp [pureMap]⟩
        rw [Finset.sum_eq_single i]
        · simp [pureMap]
        · intro j _ hji; simp [pureMap, hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hBpure, Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.prod_eq_single i]
    · simp [pureMap, divPow_smul]
    · intro j _ hji
      simp [pureMap, hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hterm_decomp : ∀ b ∈ B_mix,
      ∃ (ℓ : Fin d) (a : Fin s) (w_b : SqZeroAlg K m),
        w_b.IsHomog (p ^ s - p ^ a.1) ∧
        ∏ i : Fin d, divPow (γ i • u i) (b i).1 = divPow (u ℓ) (p ^ a.1) * w_b := by
    intro b hb
    have hsum : ∑ i : Fin d, (b i).1 = p ^ s := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    have hlt : ∀ i : Fin d, (b i).1 < p ^ s := (Finset.mem_filter.mp hb).2
    have hex_pos : ∃ i : Fin d, 0 < (b i).1 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin d, (b i).1 = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
      have hpos : 0 < p ^ s := pow_pos hp.pos s
      omega
    obtain ⟨ℓ, hℓ_pos⟩ := hex_pos
    obtain ⟨a, ha_le, ha_ne⟩ := exists_prime_pow_choose_ne_zero (K := K) hp s (b ℓ).1 hℓ_pos (hlt ℓ)
    let c₀ : K := (((b ℓ).1.choose (p ^ a.1) : ℕ) : K)
    let rest : SqZeroAlg K m :=
      (c₀⁻¹ * (γ ℓ ^ (b ℓ).1)) •
        (divPow (u ℓ) ((b ℓ).1 - p ^ a.1) *
          ∏ i ∈ Finset.univ.erase ℓ, divPow (γ i • u i) (b i).1)
    refine ⟨ℓ, a, rest, ?_, ?_⟩
    · refine SqZeroAlg.IsHomog.smul _ ?_
      have hdeg_rest :
          (divPow (u ℓ) ((b ℓ).1 - p ^ a.1)).IsHomog ((b ℓ).1 - p ^ a.1) :=
        divPow_isHomog _ _
      have hdeg_prod :
          (∏ i ∈ Finset.univ.erase ℓ, divPow (γ i • u i) (b i).1).IsHomog
            (∑ i ∈ Finset.univ.erase ℓ, (b i).1) :=
        SqZeroAlg.IsHomog.prod _ _ _ fun i _ => divPow_isHomog _ _
      have htot : ((b ℓ).1 - p ^ a.1) + ∑ i ∈ Finset.univ.erase ℓ, (b i).1 = p ^ s - p ^ a.1 := by
        have hsum_split : (b ℓ).1 + ∑ i ∈ Finset.univ.erase ℓ, (b i).1 = p ^ s := by
          rw [Finset.add_sum_erase Finset.univ (fun i => (b i).1) (Finset.mem_univ ℓ)]
          exact hsum
        omega
      simpa only [htot] using hdeg_rest.mul hdeg_prod
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ), divPow_smul]
      have hmul_dp : divPow (u ℓ) (p ^ a.1) * divPow (u ℓ) ((b ℓ).1 - p ^ a.1) =
          c₀ • divPow (u ℓ) (b ℓ).1 := by
        rw [divPow_mul, Nat.add_sub_of_le ha_le]
      rw [Algebra.mul_smul_comm, ← mul_assoc, hmul_dp, Algebra.smul_mul_assoc,
          Algebra.smul_mul_assoc, smul_smul]
      congr 1
      calc γ ℓ ^ (b ℓ).1 = c₀⁻¹ * c₀ * γ ℓ ^ (b ℓ).1 := by rw [inv_mul_cancel₀ ha_ne, one_mul]
        _ = c₀⁻¹ * γ ℓ ^ (b ℓ).1 * c₀ := by ring
  choose ℓ_of a_of w_of hw_hom hw_eq using hterm_decomp
  let w : Fin d → Fin s → SqZeroAlg K m := fun ℓ a =>
    ∑ b ∈ B_mix.attach, if ℓ_of b.1 b.2 = ℓ ∧ a_of b.1 b.2 = a then w_of b.1 b.2 else 0
  refine ⟨w, ?_, ?_⟩
  · intro ℓ a
    refine sqZeroAlg_isHomog_sum B_mix.attach _ _ fun b _ => ?_
    split_ifs with h
    · rw [← h.2]; exact hw_hom b.1 b.2
    · exact SqZeroAlg.IsHomog.zero _
  · change (∑ b ∈ B, ∏ i : Fin d, divPow (γ i • u i) (b i).1) -
        ∑ i : Fin d, (γ i ^ (p ^ s)) • divPow (u i) (p ^ s) = _
    rw [hpart, Finset.sum_union hdisj, hpure_eq, add_sub_cancel_left]
    have hsum_mix :
        ∑ b ∈ B_mix, (∏ i : Fin d, divPow (γ i • u i) (b i).1) =
        ∑ b ∈ B_mix.attach, divPow (u (ℓ_of b.1 b.2)) (p ^ (a_of b.1 b.2).1) * w_of b.1 b.2 := by
      rw [← Finset.sum_attach B_mix]
      refine Finset.sum_congr rfl fun b _ => hw_eq b.1 b.2
    rw [hsum_mix]
    symm
    calc
      ∑ ℓ : Fin d, ∑ a : Fin s, divPow (u ℓ) (p ^ a.1) * w ℓ a
          = ∑ ℓ : Fin d, ∑ a : Fin s, ∑ b ∈ B_mix.attach,
              if ℓ_of b.1 b.2 = ℓ ∧ a_of b.1 b.2 = a then
                divPow (u ℓ) (p ^ a.1) * w_of b.1 b.2
              else 0 := by
            refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> simp
      _ = ∑ ℓ : Fin d, ∑ b ∈ B_mix.attach, ∑ a : Fin s,
            if ℓ_of b.1 b.2 = ℓ ∧ a_of b.1 b.2 = a then
              divPow (u ℓ) (p ^ a.1) * w_of b.1 b.2
            else 0 := by
            refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_comm
      _ = ∑ b ∈ B_mix.attach, ∑ ℓ : Fin d, ∑ a : Fin s,
            if ℓ_of b.1 b.2 = ℓ ∧ a_of b.1 b.2 = a then
              divPow (u ℓ) (p ^ a.1) * w_of b.1 b.2
            else 0 := Finset.sum_comm
      _ = ∑ b ∈ B_mix.attach, divPow (u (ℓ_of b.1 b.2)) (p ^ (a_of b.1 b.2).1) * w_of b.1 b.2 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single (ℓ_of b.1 b.2)]
            · rw [Finset.sum_eq_single (a_of b.1 b.2)]
              · simp
              · intro a _ hne; simp [hne.symm]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            · intro ℓ _ hne
              refine Finset.sum_eq_zero fun a _ => ?_
              simp [hne.symm]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Characteristic-`p` geometric sum identity:
    `∑_{b < p} x^b y^{p - 1 - b} = (x - y)^{p - 1}` in any commutative ring of characteristic `p`. -/
lemma sum_pow_mul_pow_eq_sub_pow {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : p.Prime) (x y : R) :
    ∑ b ∈ Finset.range p, x ^ b * y ^ (p - 1 - b) = (x - y) ^ (p - 1) := by
  symm
  rw [sub_eq_add_neg, add_pow, Nat.sub_add_cancel hp.one_le]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb_lt : b < p := Finset.mem_range.mp hb
  have hch_z : (((p - 1).choose b : ℕ) : ZMod p) = (-1 : ZMod p) ^ b := by
    simpa only [pow_one] using choose_prime_pow_sub_one_eq_neg_one_pow hp le_rfl (by simpa using hb_lt)
  have hch : (((p - 1).choose b : ℕ) : R) = (-1 : R) ^ b := by
    by_cases hp2 : p = 2
    · subst hp2
      have hsub : 2 - 1 = 1 := rfl
      have hneg : (-1 : R) = 1 := by
        have := CharP.cast_eq_zero R 2
        have h11 : (1 : R) + 1 = 0 := by exact_mod_cast this
        exact eq_neg_of_add_eq_zero_right h11 |>.symm
      rw [hneg, one_pow]
      interval_cases b <;> simp
    · have hb_mod : Even b ∨ Odd b := Nat.even_or_odd b
      rcases hb_mod with hev | hod
      · rw [hev.neg_one_pow] at hch_z ⊢
        simpa using natCast_eq_natCast_of_zmod (R := R)
          (show ((p - 1).choose b : ZMod p) = ((1 : ℕ) : ZMod p) by simpa using hch_z)
      · rw [hod.neg_one_pow] at hch_z ⊢
        have hnegZ : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
          rw [Nat.cast_sub hp.one_le, Nat.cast_one, ZMod.natCast_self, zero_sub]
        have hnegR : (-1 : R) = ((p - 1 : ℕ) : R) := by
          rw [Nat.cast_sub hp.one_le, Nat.cast_one, CharP.cast_eq_zero R p, zero_sub]
        rw [hnegZ] at hch_z
        rw [hnegR]
        exact natCast_eq_natCast_of_zmod hch_z
  rw [hch]
  have hneg1 : (-1 : R) ^ (p - 1 - b) * (-1 : R) ^ b = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (show b ≤ p - 1 by omega)]
    by_cases hp2 : p = 2
    · subst hp2
      have hneg : (-1 : R) = 1 := by
        have h11 : (1 : R) + 1 = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
        exact (eq_neg_of_add_eq_zero_right h11).symm
      rw [hneg, one_pow]
    · have hev : Even (p - 1) := by
        rcases hp.odd_of_ne_two hp2 with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      exact hev.neg_one_pow
  calc
    x ^ b * (-y) ^ (p - 1 - b) * (-1 : R) ^ b
        = x ^ b * (((-1 : R) * y) ^ (p - 1 - b)) * (-1 : R) ^ b := by rw [neg_one_mul]
    _ = x ^ b * y ^ (p - 1 - b) * ((-1 : R) ^ (p - 1 - b) * (-1 : R) ^ b) := by
        rw [mul_pow]; ring
    _ = x ^ b * y ^ (p - 1 - b) := by rw [hneg1, mul_one]

end CharPIdentities

end AdditiveBases.PrimePower