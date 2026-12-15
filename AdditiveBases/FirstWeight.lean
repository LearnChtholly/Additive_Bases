module

/-
  AdditiveBases/FirstWeight.lean
  Proposition 7 (Section 6 of "Additive bases over prime fields via a weighted Koszul complex"):
  For every field `K` of odd prime characteristic `p` and linearly independent linear forms
  `u₁, ..., uₙ` spanning `U ≤ A₁`:
    `H^h(C) = 0` for all `h < B(U)`, and
    `H^h(C₀) = 0` for all `h < B(U) - p n`.
-/
public import AdditiveBases.Cohomology
public import AdditiveBases.Fiber
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases

section PolyEquiv

/-! ### Helper: Linear change of variables, `renameRingEquiv`, and iterated `evalZeroHom` -/

/-- Ring equivalence on `MvPolynomial` induced by an equivalence of variable types. -/
def renameRingEquiv (K : Type*) [CommRing K] {σ τ : Type*} (e : σ ≃ τ) :
    MvPolynomial σ K ≃+* MvPolynomial τ K :=
  (MvPolynomial.renameEquiv K e).toRingEquiv

@[simp] lemma renameRingEquiv_apply {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPolynomial σ K) :
    renameRingEquiv K e f = MvPolynomial.rename e f := rfl

@[simp] lemma renameRingEquiv_C {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ) (c : K) :
    renameRingEquiv K e (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [renameRingEquiv]

@[simp] lemma renameRingEquiv_X {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ) (i : σ) :
    renameRingEquiv K e (MvPolynomial.X i) = MvPolynomial.X (e i) := by
  simp [renameRingEquiv]

lemma renameRingEquiv_coeff {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ)
    (f : MvPolynomial σ K) (deg : τ →₀ ℕ) :
    (renameRingEquiv K e f).coeff deg = f.coeff (deg.mapDomain e.symm) := by
  rw [renameRingEquiv_apply]
  have h1 := MvPolynomial.coeff_rename_mapDomain e e.injective f (deg.mapDomain e.symm)
  have h2 : Finsupp.mapDomain e (deg.mapDomain e.symm) = deg := by
    rw [← Finsupp.mapDomain_comp]
    have hid : (e ∘ e.symm) = id := funext e.apply_symm_apply
    rw [hid, Finsupp.mapDomain_id]
  rwa [h2] at h1

lemma renameRingEquiv_isPolyHomog {K : Type*} [CommRing K] {σ τ : Type*} (e : σ ≃ τ) {b : ℕ}
    {f : MvPolynomial σ K} (hf : IsPolyHomog b f) :
    IsPolyHomog b (renameRingEquiv K e f) := by
  intro deg hdeg
  rw [renameRingEquiv_coeff]
  apply hf
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  exact hdeg

lemma renameRingEquiv_isJDeg {K : Type*} [CommRing K] {d₁ d₂ m n j : ℕ} (e : Fin d₁ ≃ Fin d₂)
    {x : ExtMod (MvPolynomial (Fin d₁) K) m n} (hx : IsJDeg j x) :
    IsJDeg j (ExtMod.mapExt (renameRingEquiv K e).toRingHom x) := by
  intro S I deg hne
  simp only [ExtMod.mapExt_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    renameRingEquiv_coeff] at hne
  have h1 := hx S I (deg.mapDomain e.symm) hne
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h1

/-- Ring equivalence on `MvPolynomial (Fin n) K` induced by an invertible matrix `P`
    (with inverse `Q`): sends `X i ↦ ∑ j, C (Q i j) * X j` and inverse `X j ↦ ∑ i, C (P j i) * X i`,
    so `∑ i, C (P k i) * X i ↦ X k`. -/
def mvPolyLinearEquiv {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin n) K :=
  let f : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun i => ∑ j : Fin n, MvPolynomial.C (Q i j) * MvPolynomial.X j
  let g : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun j => ∑ i : Fin n, MvPolynomial.C (P j i) * MvPolynomial.X i
  have hgf : g.comp f = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f, g]
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply, f, g, MvPolynomial.eval₂Hom_X',
        map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin n,
          ∑ j : Fin n, MvPolynomial.C (Q i j) * (MvPolynomial.C (P j k) * MvPolynomial.X k) =
          MvPolynomial.C ((Q * P) i k) * MvPolynomial.X k := by
        intro k
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
      simp_rw [hterm, hQP, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact absurd (Finset.mem_univ i) h
  have hfg : f.comp g = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f, g]
    · intro j
      simp only [RingHom.comp_apply, RingHom.id_apply, f, g, MvPolynomial.eval₂Hom_X',
        map_sum, map_mul, MvPolynomial.eval₂Hom_C, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin n,
          ∑ i : Fin n, MvPolynomial.C (P j i) * (MvPolynomial.C (Q i k) * MvPolynomial.X k) =
          MvPolynomial.C ((P * Q) j k) * MvPolynomial.X k := by
        intro k
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
      simp_rw [hterm, hPQ, Matrix.one_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
  { toFun := f
    invFun := g
    left_inv := fun x => congrArg (fun h : MvPolynomial (Fin n) K →+* _ => h x) hgf
    right_inv := fun x => congrArg (fun h : MvPolynomial (Fin n) K →+* _ => h x) hfg
    map_mul' := f.map_mul
    map_add' := f.map_add }

@[simp] lemma mvPolyLinearEquiv_C {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (c : K) :
    mvPolyLinearEquiv P Q hPQ hQP (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [mvPolyLinearEquiv]

@[simp] lemma mvPolyLinearEquiv_X {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (i : Fin n) :
    mvPolyLinearEquiv P Q hPQ hQP (MvPolynomial.X i) =
      ∑ j : Fin n, MvPolynomial.C (Q i j) * MvPolynomial.X j := by
  simp [mvPolyLinearEquiv]

lemma mvPolyLinearEquiv_linForm {K : Type*} [CommRing K] {n : ℕ}
    (P Q : Matrix (Fin n) (Fin n) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (k : Fin n) :
    mvPolyLinearEquiv P Q hPQ hQP (∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i) =
      MvPolynomial.X k := by
  have h1 : (mvPolyLinearEquiv P Q hPQ hQP).symm (MvPolynomial.X k) =
      ∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i := by
    simp [mvPolyLinearEquiv]
  rw [← h1]
  exact (mvPolyLinearEquiv P Q hPQ hQP).apply_symm_apply (MvPolynomial.X k)

lemma isPolyHomog_sum {K : Type*} [CommRing K] {σ ι : Type*} {b : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial σ K) (hf : ∀ i ∈ s, IsPolyHomog b (f i)) :
    IsPolyHomog b (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsPolyHomog.zero b
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isPolyHomog_C_mul_X {K : Type*} [CommRing K] {σ : Type*} (c : K) (i : σ) :
    IsPolyHomog 1 (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial σ K) := by
  simpa using (IsPolyHomog.C c).mul (IsPolyHomog.X i)

/-- Ring-equiv base change transfers `IsBoundary`, `IsCycle`, and `CohomVanishes` for `koszulDiff`. -/
lemma isBoundary_mapExt_equiv_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m n p : ℕ} {u : Fin n → Fin m → R} {τ : Fin n → R} {h : ℤ}
    {x : ExtMod R m n} :
    IsBoundary p (ExtMod.koszulDiff p (fun i a => e (u i a)) (fun i => e (τ i))) h
      (ExtMod.mapExt e.toRingHom x) ↔
    IsBoundary p (ExtMod.koszulDiff p u τ) h x := by
  have hcomp_l : ∀ z : ExtMod R m n, ExtMod.mapExt e.symm.toRingHom (ExtMod.mapExt e.toRingHom z) = z := by
    intro z; ext q; simp
  constructor
  · rintro ⟨y', hy'_wt, hDy'⟩
    refine ⟨ExtMod.mapExt e.symm.toRingHom y', ExtMod.mapExt_isWeight _ hy'_wt, ?_⟩
    have h1 := ExtMod.mapExt_koszulDiff e.symm.toRingHom p
      (fun i a => e (u i a)) (fun i => e (τ i)) y'
    have hu : (fun i a => e.symm.toRingHom (e (u i a))) = u := by
      ext i a; exact e.symm_apply_apply (u i a)
    have hτ : (fun i => e.symm.toRingHom (e (τ i))) = τ := by
      ext i; exact e.symm_apply_apply (τ i)
    rw [hu, hτ] at h1
    rw [← h1, hDy', hcomp_l]
  · rintro ⟨y, hy_wt, hDy⟩
    refine ⟨ExtMod.mapExt e.toRingHom y, ExtMod.mapExt_isWeight _ hy_wt, ?_⟩
    have h1 := ExtMod.mapExt_koszulDiff e.toRingHom p u τ y
    have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
    have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
    rw [hu, hτ] at h1
    rw [← h1, hDy]

lemma isCycle_mapExt_equiv_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m n p : ℕ} {u : Fin n → Fin m → R} {τ : Fin n → R} {h : ℤ}
    {x : ExtMod R m n} :
    IsCycle p (ExtMod.koszulDiff p (fun i a => e (u i a)) (fun i => e (τ i))) h
      (ExtMod.mapExt e.toRingHom x) ↔
    IsCycle p (ExtMod.koszulDiff p u τ) h x := by
  constructor
  · rintro ⟨hw, hD⟩
    refine ⟨?_, ?_⟩
    · have h1 := ExtMod.mapExt_isWeight e.symm.toRingHom hw
      have h2 : ExtMod.mapExt e.symm.toRingHom (ExtMod.mapExt e.toRingHom x) = x := by ext q; simp
      rwa [h2] at h1
    · have h1 := congrArg (ExtMod.mapExt e.symm.toRingHom) hD
      have hcomm := ExtMod.mapExt_koszulDiff e.toRingHom p u τ x
      have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
      have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
      rw [hu, hτ] at hcomm
      rw [← hcomm] at h1
      have h2 : ExtMod.mapExt e.symm.toRingHom (ExtMod.mapExt e.toRingHom (ExtMod.koszulDiff p u τ x)) =
          ExtMod.koszulDiff p u τ x := by ext q; simp
      rw [h2, ExtMod.mapExt_zero] at h1
      exact h1
  · rintro ⟨hw, hD⟩
    refine ⟨ExtMod.mapExt_isWeight e.toRingHom hw, ?_⟩
    have hcomm := ExtMod.mapExt_koszulDiff e.toRingHom p u τ x
    have hu : (fun i a => e.toRingHom (u i a)) = fun i a => e (u i a) := rfl
    have hτ : (fun i => e.toRingHom (τ i)) = fun i => e (τ i) := rfl
    rw [hu, hτ] at hcomm
    rw [← hcomm, hD, ExtMod.mapExt_zero]

lemma cohomVanishes_mapExt_equiv_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {m n p : ℕ} {u : Fin n → Fin m → R} {τ : Fin n → R} {h : ℤ} :
    CohomVanishes p (ExtMod.koszulDiff p (fun i a => e (u i a)) (fun i => e (τ i))) h ↔
    CohomVanishes p (ExtMod.koszulDiff p u τ) h := by
  constructor
  · intro hS x hx
    exact (isBoundary_mapExt_equiv_iff e).mp (hS _ ((isCycle_mapExt_equiv_iff e).mpr hx))
  · intro hR x' hx'
    have hx_eq : ExtMod.mapExt e.toRingHom (ExtMod.mapExt e.symm.toRingHom x') = x' := by ext q; simp
    rw [← hx_eq] at hx' ⊢
    exact (isBoundary_mapExt_equiv_iff e).mpr (hR _ ((isCycle_mapExt_equiv_iff e).mp hx'))

/-- Iterated elimination of the first `k` variables from `MvPolynomial (Fin (k + r)) K`
    to `MvPolynomial (Fin r) K`. -/
def evalDropHom (K : Type*) [CommRing K] :
    (k r : ℕ) → MvPolynomial (Fin (k + r)) K →+* MvPolynomial (Fin r) K
  | 0, r =>
    (renameRingEquiv K (finCongr (zero_add r))).toRingHom
  | k + 1, r =>
    (evalDropHom K k r).comp
      ((evalZeroHom K (k + r)).comp
        (renameRingEquiv K (finCongr (Nat.succ_add k r))).toRingHom)

@[simp] lemma evalDropHom_C (K : Type*) [CommRing K] (k r : ℕ) (c : K) :
    evalDropHom K k r (MvPolynomial.C c) = MvPolynomial.C c := by
  induction k with
  | zero => simp [evalDropHom]
  | succ k ih => simp [evalDropHom, ih]

/-- Clean evaluation formula for `evalDropHom` on `X i` using `Nat` value. -/
lemma evalDropHom_X (K : Type*) [CommRing K] :
    ∀ (k r : ℕ) (i : Fin (k + r)),
      evalDropHom K k r (MvPolynomial.X i) =
        if h : (i : ℕ) < k then 0 else MvPolynomial.X ⟨(i : ℕ) - k, by omega⟩
  | 0, r, i => by
    have hnot : ¬ (i : ℕ) < 0 := Nat.not_lt_zero _
    rw [dite_eq_right hnot]
    simp only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, renameRingEquiv_X]
    congr 1
  | k + 1, r, i => by
    simp only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      renameRingEquiv_X]
    by_cases h0 : (i : ℕ) = 0
    · have hi0 : finCongr (Nat.succ_add k r) i = (0 : Fin ((k + r) + 1)) := by
        ext; simpa using h0
      rw [hi0, evalZeroHom_X_zero, map_zero, dite_eq_left (by omega)]
    · have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero h0
      let j' : Fin (k + r) := ⟨(i : ℕ) - 1, by omega⟩
      have hisucc : finCongr (Nat.succ_add k r) i = j'.succ := by
        ext; simp [j']; omega
      rw [hisucc, evalZeroHom_X_succ, evalDropHom_X K k r j']
      by_cases hlt : (i : ℕ) < k + 1
      · have hlt' : (j' : ℕ) < k := by simp [j']; omega
        rw [dite_eq_left hlt', dite_eq_left hlt]
      · have hlt' : ¬ (j' : ℕ) < k := by simp [j']; omega
        rw [dite_eq_right hlt', dite_eq_right hlt]
        congr 1
        ext; simp [j']; omega

lemma evalDropHom_X_lt (K : Type*) [CommRing K]
    (k r : ℕ) (i : Fin (k + r)) (hi : (i : ℕ) < k) :
    evalDropHom K k r (MvPolynomial.X i) = 0 := by
  rw [evalDropHom_X, dite_eq_left hi]

/-- Iterated vanishing along `evalDropHom`: dropping `k` variables shifts the vanishing threshold
    down by `p * k`. -/
lemma evalDropHom_vanishing {K : Type*} [CommRing K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) :
    ∀ (k r : ℕ) (τ : Fin n → MvPolynomial (Fin (k + r)) K) (B : ℤ),
      (∀ h < B, CohomVanishes p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) h) →
      ∀ h < B - (p : ℤ) * (k : ℤ),
        CohomVanishes p
          (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a))
            (fun i => evalDropHom K k r (τ i))) h
  | 0, r, τ, B, hvan, h, hh => by
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hh
    let e := renameRingEquiv K (finCongr (zero_add r))
    have h1 := (cohomVanishes_mapExt_equiv_iff e (p := p)
      (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h)).mpr (hvan h hh)
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    simpa only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu] using h1
  | k + 1, r, τ, B, hvan, h, hh => by
    let e := renameRingEquiv K (finCongr (Nat.succ_add k r))
    let τ₁ : Fin n → MvPolynomial (Fin ((k + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin n → MvPolynomial (Fin (k + r)) K := fun i => evalZeroHom K (k + r) (τ₁ i)
    have hvan₁ : ∀ h' < B, CohomVanishes p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (cohomVanishes_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
        ext i a; simp [e]
      simpa only [hu] using h1
    have hvan₂ : ∀ h' < B - (p : ℤ), CohomVanishes p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      let _ : CharP (MvPolynomial (Fin ((k + r) + 1)) K) p := mvPoly_charP
      have hcomm : ∀ x, ExtMod.mapExt (evalZeroHom K (k + r))
          (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
          ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₂
            (ExtMod.mapExt (evalZeroHom K (k + r)) x) := by
        intro x
        have h1 := ExtMod.mapExt_koszulDiff (evalZeroHom K (k + r)) p
          (fun i a => MvPolynomial.C (u i a)) τ₁ x
        simpa only [evalZeroHom_C] using h1
      exact lemma3_vanishing
        (evalZeroHom K (k + r)) (evalZeroHom_surjective K (k + r))
        (MvPolynomial.X (0 : Fin ((k + r) + 1))) (mvPoly_X_regular _)
        (evalZeroHom_ker K (k + r)) _ _
        (fun _ _ hx => ExtMod.koszulDiff_isWeight hp.one_le _ _ hx)
        (fun x => ExtMod.koszulDiff_sq hp _ _ x)
        hcomm
        (hvan₁ h' (by linarith [Nat.cast_nonneg (α := ℤ) p]))
        (hvan₁ (h' + (p : ℤ)) (by linarith))
    have hh' : h < (B - (p : ℤ)) - (p : ℤ) * (k : ℤ) := by
      push_cast at hh; linarith
    have hrec := evalDropHom_vanishing hp u k r τ₂ (B - (p : ℤ)) hvan₂ h hh'
    simpa only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      τ₁, τ₂, e] using hrec

/-- Iterated connecting lift along `evalDropHom` (without `j`-grading):
    lifts a cycle `w` killed by `X 0, ..., X (k - 1)` from weight `b` to weight `b - p * k`,
    preserving the cohomology annihilator as a module over the original polynomial ring. -/
lemma evalDropHom_connecting_lift {K : Type*} [CommRing K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) :
    ∀ (k r : ℕ) (τ : Fin n → MvPolynomial (Fin (k + r)) K) (b : ℤ)
      (w : ExtMod (MvPolynomial (Fin (k + r)) K) m n),
      (∀ h < b, CohomVanishes p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) h) →
      IsCycle p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) b w →
      (∀ (i : Fin (k + r)), (i : ℕ) < k →
        IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) b
          ((MvPolynomial.X i : MvPolynomial (Fin (k + r)) K) • w)) →
      let D := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ
      let D' := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a))
                  (fun i => evalDropHom K k r (τ i))
      ∃ w' : ExtMod (MvPolynomial (Fin r) K) m n,
        IsCycle p D' (b - (p : ℤ) * (k : ℤ)) w' ∧
        ∀ f : MvPolynomial (Fin (k + r)) K,
          IsBoundary p D' (b - (p : ℤ) * (k : ℤ)) (evalDropHom K k r f • w') ↔
            IsBoundary p D b (f • w)
  | 0, r, τ, b, w, _, hw_cyc, _ => by
    dsimp only
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    let e := renameRingEquiv K (finCongr (zero_add r))
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    refine ⟨ExtMod.mapExt e.toRingHom w, ?_, ?_⟩
    · have h1 := (isCycle_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := w)).mpr hw_cyc
      simpa only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
    · intro f
      have h1 := isBoundary_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [ExtMod.mapExt_smul] at h1
      simpa only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
  | k + 1, r, τ, b, w, hvan, hw_cyc, hkill => by
    dsimp only
    let e := renameRingEquiv K (finCongr (Nat.succ_add k r))
    let τ₁ : Fin n → MvPolynomial (Fin ((k + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin n → MvPolynomial (Fin (k + r)) K := fun i => evalZeroHom K (k + r) (τ₁ i)
    let w₁ : ExtMod (MvPolynomial (Fin ((k + r) + 1)) K) m n := ExtMod.mapExt e.toRingHom w
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    have hvan₁ : ∀ h' < b, CohomVanishes p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (cohomVanishes_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      simpa only [hu] using h1
    have hkill0 : IsBoundary p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁) b
        ((MvPolynomial.X (0 : Fin ((k + r) + 1)) : MvPolynomial (Fin ((k + r) + 1)) K) • w₁) := by
      have hk0 := hkill ⟨0, by omega⟩ (by simp)
      have h1 := (isBoundary_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r)) : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hk0
      rw [ExtMod.mapExt_smul] at h1
      have hX0 : e.toRingHom (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r))) =
          MvPolynomial.X (0 : Fin ((k + r) + 1)) := by
        simp [e]
      simpa only [hu, hX0, w₁] using h1
    let _ : CharP (MvPolynomial (Fin ((k + r) + 1)) K) p := mvPoly_charP
    have hcomm : ∀ x, ExtMod.mapExt (evalZeroHom K (k + r))
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
        ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₂
          (ExtMod.mapExt (evalZeroHom K (k + r)) x) := by
      intro x
      have h1 := ExtMod.mapExt_koszulDiff (evalZeroHom K (k + r)) p
        (fun i a => MvPolynomial.C (u i a)) τ₁ x
      simpa only [evalZeroHom_C] using h1
    have hvan_bp : CohomVanishes p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁) (b - (p : ℤ)) :=
      hvan₁ (b - (p : ℤ)) (by have := hp.pos; omega)
    obtain ⟨z₁, _, _, hw₂_cyc, hw₂_ann⟩ := lemma3_connecting_lift
      (evalZeroHom K (k + r)) (evalZeroHom_surjective K (k + r))
      (MvPolynomial.X (0 : Fin ((k + r) + 1))) (mvPoly_X_regular _)
      (evalZeroHom_ker K (k + r)) _ _
      (fun _ _ hx => ExtMod.koszulDiff_isWeight hp.one_le _ _ hx)
      (fun x => ExtMod.koszulDiff_sq hp _ _ x)
      hcomm hvan_bp hkill0
    let w₂ : ExtMod (MvPolynomial (Fin (k + r)) K) m n := ExtMod.mapExt (evalZeroHom K (k + r)) z₁
    have hvan₂ : ∀ h' < b - (p : ℤ), CohomVanishes p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      exact lemma3_vanishing
        (evalZeroHom K (k + r)) (evalZeroHom_surjective K (k + r))
        (MvPolynomial.X (0 : Fin ((k + r) + 1))) (mvPoly_X_regular _)
        (evalZeroHom_ker K (k + r)) _ _
        (fun _ _ hx => ExtMod.koszulDiff_isWeight hp.one_le _ _ hx)
        (fun x => ExtMod.koszulDiff_sq hp _ _ x)
        hcomm
        (hvan₁ h' (by have := hp.pos; omega))
        (hvan₁ (h' + (p : ℤ)) (by omega))
    have hkill₂ : ∀ (j : Fin (k + r)), (j : ℕ) < k →
        IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₂) (b - (p : ℤ))
          ((MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) • w₂) := by
      intro j hj
      have hXeq : (MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) =
          evalZeroHom K (k + r) (MvPolynomial.X j.succ) := (evalZeroHom_X_succ K (k + r) j).symm
      rw [hXeq, hw₂_ann]
      let i_orig : Fin ((k + 1) + r) := ⟨(j : ℕ) + 1, by omega⟩
      have hki := hkill i_orig (by simp [i_orig]; omega)
      have h1 := (isBoundary_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X i_orig : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hki
      rw [ExtMod.mapExt_smul] at h1
      have hXi : e.toRingHom (MvPolynomial.X i_orig) = MvPolynomial.X j.succ := by
        simp only [e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, renameRingEquiv_X]
        congr 1
      simpa only [hu, hXi, w₁] using h1
    obtain ⟨w', hw'_cyc, hw'_ann⟩ :=
      evalDropHom_connecting_lift hp u k r τ₂ (b - (p : ℤ)) w₂ hvan₂ hw₂_cyc hkill₂
    have hb_eq : (b - (p : ℤ)) - (p : ℤ) * (k : ℤ) = b - (p : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    refine ⟨w', ?_, ?_⟩
    · rw [← hb_eq]
      simpa only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using hw'_cyc
    · intro f
      rw [← hb_eq]
      have h1 := hw'_ann (evalZeroHom K (k + r) (e.toRingHom f))
      have h2 := hw₂_ann (e.toRingHom f)
      have h3 := isBoundary_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [ExtMod.mapExt_smul] at h3
      have h3' : IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁) b
          (e.toRingHom f • w₁) ↔
          IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) b (f • w) := by
        simpa only [hu, w₁] using h3
      simpa only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using h1.trans (h2.trans h3')

/-- Graded version of `evalDropHom_connecting_lift` (tracking `IsJDeg`, used for Case `S = ∅`). -/
lemma evalDropHom_connecting_lift_jDeg {K : Type*} [CommRing K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) :
    ∀ (k r jw : ℕ) (τ : Fin n → MvPolynomial (Fin (k + r)) K),
      (∀ i, IsPolyHomog 1 (τ i)) → ∀ (b : ℤ)
      (w : ExtMod (MvPolynomial (Fin (k + r)) K) m n),
      IsJDeg jw w →
      (∀ h < b, CohomVanishes p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) h) →
      IsCycle p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) b w →
      (∀ (i : Fin (k + r)), (i : ℕ) < k →
        IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) b
          ((MvPolynomial.X i : MvPolynomial (Fin (k + r)) K) • w)) →
      let D := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ
      let D' := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a))
                  (fun i => evalDropHom K k r (τ i))
      ∃ w' : ExtMod (MvPolynomial (Fin r) K) m n,
        IsCycle p D' (b - (p : ℤ) * (k : ℤ)) w' ∧
        IsJDeg (jw + k) w' ∧
        ∀ f : MvPolynomial (Fin (k + r)) K,
          IsBoundary p D' (b - (p : ℤ) * (k : ℤ)) (evalDropHom K k r f • w') ↔
            IsBoundary p D b (f • w)
  | 0, r, jw, τ, _, b, w, hjw, _, hw_cyc, _ => by
    dsimp only
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero]
    let e := renameRingEquiv K (finCongr (zero_add r))
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    refine ⟨ExtMod.mapExt e.toRingHom w, ?_, renameRingEquiv_isJDeg (finCongr (zero_add r)) hjw, ?_⟩
    · have h1 := (isCycle_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := w)).mpr hw_cyc
      simpa only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
    · intro f
      have h1 := isBoundary_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [ExtMod.mapExt_smul] at h1
      simpa only [evalDropHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hu, e] using h1
  | k + 1, r, jw, τ, hτ, b, w, hjw, hvan, hw_cyc, hkill => by
    dsimp only
    let e := renameRingEquiv K (finCongr (Nat.succ_add k r))
    let τ₁ : Fin n → MvPolynomial (Fin ((k + r) + 1)) K := fun i => e (τ i)
    let τ₂ : Fin n → MvPolynomial (Fin (k + r)) K := fun i => evalZeroHom K (k + r) (τ₁ i)
    let w₁ : ExtMod (MvPolynomial (Fin ((k + r) + 1)) K) m n := ExtMod.mapExt e.toRingHom w
    have hu : (fun i a => e (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e]
    have hτ₁ : ∀ i, IsPolyHomog 1 (τ₁ i) := fun i =>
      renameRingEquiv_isPolyHomog (finCongr (Nat.succ_add k r)) (hτ i)
    have hτ₂ : ∀ i, IsPolyHomog 1 (τ₂ i) := fun i => evalZeroHom_isPolyHomog (hτ₁ i)
    have hjw₁ : IsJDeg jw w₁ := renameRingEquiv_isJDeg (finCongr (Nat.succ_add k r)) hjw
    have hvan₁ : ∀ h' < b, CohomVanishes p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁) h' := by
      intro h' hh'
      have h1 := (cohomVanishes_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := h')).mpr (hvan h' hh')
      simpa only [hu] using h1
    have hkill0 : IsBoundary p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁) b
        ((MvPolynomial.X (0 : Fin ((k + r) + 1)) : MvPolynomial (Fin ((k + r) + 1)) K) • w₁) := by
      have hk0 := hkill ⟨0, by omega⟩ (by simp)
      have h1 := (isBoundary_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r)) : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hk0
      rw [ExtMod.mapExt_smul] at h1
      have hX0 : e.toRingHom (MvPolynomial.X (⟨0, by omega⟩ : Fin ((k + 1) + r))) =
          MvPolynomial.X (0 : Fin ((k + r) + 1)) := by
        simp [e]
      simpa only [hu, hX0, w₁] using h1
    have hvan_bp : CohomVanishes p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁) (b - (p : ℤ)) :=
      hvan₁ (b - (p : ℤ)) (by have := hp.pos; omega)
    obtain ⟨z₁, _, _, _, hw₂_cyc, hw₂_j, hw₂_ann⟩ :=
      lemma3_connecting_lift_jDeg hp u τ₁ hτ₁ hjw₁ hvan_bp hkill0
    let w₂ : ExtMod (MvPolynomial (Fin (k + r)) K) m n := ExtMod.mapExt (evalZeroHom K (k + r)) z₁
    let _ : CharP (MvPolynomial (Fin ((k + r) + 1)) K) p := mvPoly_charP
    have hcomm : ∀ x, ExtMod.mapExt (evalZeroHom K (k + r))
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁ x) =
        ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₂
          (ExtMod.mapExt (evalZeroHom K (k + r)) x) := by
      intro x
      have h1 := ExtMod.mapExt_koszulDiff (evalZeroHom K (k + r)) p
        (fun i a => MvPolynomial.C (u i a)) τ₁ x
      simpa only [evalZeroHom_C] using h1
    have hvan₂ : ∀ h' < b - (p : ℤ), CohomVanishes p
        (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₂) h' := by
      intro h' hh'
      exact lemma3_vanishing
        (evalZeroHom K (k + r)) (evalZeroHom_surjective K (k + r))
        (MvPolynomial.X (0 : Fin ((k + r) + 1))) (mvPoly_X_regular _)
        (evalZeroHom_ker K (k + r)) _ _
        (fun _ _ hx => ExtMod.koszulDiff_isWeight hp.one_le _ _ hx)
        (fun x => ExtMod.koszulDiff_sq hp _ _ x)
        hcomm
        (hvan₁ h' (by have := hp.pos; omega))
        (hvan₁ (h' + (p : ℤ)) (by omega))
    have hkill₂ : ∀ (j : Fin (k + r)), (j : ℕ) < k →
        IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₂) (b - (p : ℤ))
          ((MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) • w₂) := by
      intro j hj
      have hXeq : (MvPolynomial.X j : MvPolynomial (Fin (k + r)) K) =
          evalZeroHom K (k + r) (MvPolynomial.X j.succ) := (evalZeroHom_X_succ K (k + r) j).symm
      rw [hXeq, hw₂_ann]
      let i_orig : Fin ((k + 1) + r) := ⟨(j : ℕ) + 1, by omega⟩
      have hki := hkill i_orig (by simp [i_orig]; omega)
      have h1 := (isBoundary_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b)
        (x := (MvPolynomial.X i_orig : MvPolynomial (Fin ((k + 1) + r)) K) • w)).mpr hki
      rw [ExtMod.mapExt_smul] at h1
      have hXi : e.toRingHom (MvPolynomial.X i_orig) = MvPolynomial.X j.succ := by
        simp only [e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, renameRingEquiv_X]
        congr 1
      simpa only [hu, hXi, w₁] using h1
    obtain ⟨w', hw'_cyc, hw'_j, hw'_ann⟩ :=
      evalDropHom_connecting_lift_jDeg hp u k r (jw + 1) τ₂ hτ₂ (b - (p : ℤ)) w₂ hw₂_j hvan₂ hw₂_cyc hkill₂
    have hb_eq : (b - (p : ℤ)) - (p : ℤ) * (k : ℤ) = b - (p : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have hj_eq : (jw + 1) + k = jw + (k + 1) := by omega
    refine ⟨w', ?_, hj_eq ▸ hw'_j, ?_⟩
    · rw [← hb_eq]
      simpa only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using hw'_cyc
    · intro f
      rw [← hb_eq]
      have h1 := hw'_ann (evalZeroHom K (k + r) (e.toRingHom f))
      have h2 := hw₂_ann (e.toRingHom f)
      have h3 := isBoundary_mapExt_equiv_iff e (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := τ) (h := b) (x := f • w)
      rw [ExtMod.mapExt_smul] at h3
      have h3' : IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ₁) b
          (e.toRingHom f • w₁) ↔
          IsBoundary p (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ) b (f • w) := by
        simpa only [hu, w₁] using h3
      simpa only [evalDropHom, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        τ₁, τ₂, e] using h1.trans (h2.trans h3')

end PolyEquiv

/-! ### Helper lemmas for Proposition 7 -/

section Prop7Helpers

/-- `C₀` vanishing follows from `C` vanishing by `n` applications of `evalZeroHom`. -/
lemma cohomVanishes_C0_of_C {K : Type*} [Field K] {m n p : ℕ} [CharP K p] (hp : p.Prime)
    (u : Fin n → Fin m → K) (B : ℤ)
    (hC : ∀ h < B, CohomVanishes p
      (ExtMod.koszulDiff p
        (fun i a => MvPolynomial.C (u i a))
        (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))) h) :
    ∀ h < B - (p : ℤ) * (n : ℤ),
      CohomVanishes p (ExtMod.koszulDiff p u (fun _ => (0 : K))) h := by
  intro h hh
  let e_cong := renameRingEquiv K (finCongr (Nat.add_zero n).symm)
  have hC' : ∀ h' < B, CohomVanishes p
      (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a))
        (fun i => e_cong (MvPolynomial.X i))) h' := by
    intro h' hh'
    have h1 := (cohomVanishes_mapExt_equiv_iff e_cong (p := p)
      (u := fun i a => MvPolynomial.C (u i a))
      (τ := fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K)) (h := h')).mpr (hC h' hh')
    have hu : (fun i a => e_cong (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      ext i a; simp [e_cong]
    simpa only [hu] using h1
  have hdrop := evalDropHom_vanishing hp u n 0 (fun i => e_cong (MvPolynomial.X i)) B hC' h hh
  have hτ0 : (fun i => evalDropHom K n 0 (e_cong (MvPolynomial.X i))) =
      fun _ => (0 : MvPolynomial (Fin 0) K) := by
    funext i
    simp only [e_cong, renameRingEquiv_X]
    exact evalDropHom_X_lt K n 0 (finCongr (Nat.add_zero n).symm i) (by simp)
  rw [hτ0] at hdrop
  let e0 : MvPolynomial (Fin 0) K ≃+* K := MvPolynomial.isEmptyRingEquiv K (Fin 0)
  have hfinal := (cohomVanishes_mapExt_equiv_iff e0 (p := p)
    (u := fun i a => MvPolynomial.C (u i a))
    (τ := fun _ => (0 : MvPolynomial (Fin 0) K)) (h := h)).mpr hdrop
  have hu0 : (fun i a => e0 (MvPolynomial.C (u i a))) = u := by
    ext i a; simp [e0]
  have hτ0' : (fun (_ : Fin n) => e0 (0 : MvPolynomial (Fin 0) K)) = fun _ => (0 : K) := by
    ext i; simp
  simpa only [hu0, hτ0'] using hfinal

/-- Every element of an algebraically closed field of char `p` has a `p`-th root. -/
lemma exists_pth_root_algClosed {F : Type*} [Field F] [IsAlgClosed F]
    {p : ℕ} (hp : p.Prime) (a : F) : ∃ β : F, β ^ p = a := by
  let q : Polynomial F := Polynomial.X ^ p - Polynomial.C a
  have hdeg : q.degree ≠ 0 := by
    have hd : q.natDegree = p := by
      have hlt : (Polynomial.C a).natDegree < (Polynomial.X ^ p : Polynomial F).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        exact hp.pos
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    have := hp.pos
    omega
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨β, ?_⟩
  simp only [q, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hβ
  exact hβ

/-- Sum of `p`-th powers equals `p`-th power of sum in characteristic `p`. -/
lemma finset_sum_pow_char {R : Type*} [CommRing R] {p : ℕ} [CharP R p] (hp : p.Prime)
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

/-- List-product survival: if `L` is a list of elements in `S` and `(L.map l).prod • z` IS a boundary
    while `z` is NOT a boundary, then some prefix `y` is not a boundary and `l a₀ • y` is a boundary
    for some `a₀ ∈ S` (with `cohomAnn z ≤ cohomAnn y`). -/
lemma exists_step_annihilated {R : Type*} [CommRing R] {m n p : ℕ}
    (D : ExtMod R m n →ₗ[R] ExtMod R m n) (h : ℤ)
    (l : Fin m → R) (z : ExtMod R m n)
    (hz_cyc : IsCycle p D h z) (hz_nb : ¬ IsBoundary p D h z)
    (S : Finset (Fin m)) (L : List (Fin m)) (hL : ∀ a ∈ L, a ∈ S)
    (hkill : IsBoundary p D h ((L.map l).prod • z)) :
    ∃ (a₀ : Fin m) (y : ExtMod R m n),
      a₀ ∈ S ∧ IsCycle p D h y ∧ ¬ IsBoundary p D h y ∧
      cohomAnn p D h z ≤ cohomAnn p D h y ∧
      IsBoundary p D h (l a₀ • y) := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_smul] at hkill
    exact absurd hkill hz_nb
  | cons a t ih =>
    have haS : a ∈ S := hL a (List.mem_cons_self ..)
    have htS : ∀ b ∈ t, b ∈ S := fun b hb => hL b (List.mem_cons_of_mem a hb)
    by_cases htb : IsBoundary p D h ((t.map l).prod • z)
    · exact ih htS htb
    · refine ⟨a, (t.map l).prod • z, haS, hz_cyc.smul _, htb, ?_, ?_⟩
      · intro r hr
        rw [mem_cohomAnn] at hr ⊢
        rw [smul_comm]
        exact hr.smul _
      · simpa only [List.map_cons, List.prod_cons, mul_smul] using hkill

/-- Lift inequality for `B(U)`: projecting `U` onto `I = Sᶜ` gives `B(U) ≤ |S| + B(U')`. -/
lemma BU_le_card_add_BU_proj {F : Type*} [Field F] {p m n m' r : ℕ}
    (u : Fin n → Fin m → F) (hli : LinearIndependent F u)
    (S : Finset (Fin m))
    (hr : r = Module.finrank F (supportedOn (rowSpace (Matrix.of u)) S))
    (eI : Fin m' ≃ {a : Fin m // a ∉ S})
    (u' : Fin (n - r) → Fin m' → F)
    (hu'_li : LinearIndependent F u')
    (hu'_span : rowSpace (Matrix.of u') =
      Submodule.map
        ({ toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
          (Fin m → F) →ₗ[F] (Fin m' → F))
        (rowSpace (Matrix.of u))) :
    BU p (rowSpace (Matrix.of u)) ≤ S.card + BU p (rowSpace (Matrix.of u')) := by
  let U := rowSpace (Matrix.of u)
  let U' := rowSpace (Matrix.of u')
  let projI : (Fin m → F) →ₗ[F] (Fin m' → F) :=
    { toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hdimU : Module.finrank F U = n := by
    rw [show U = Submodule.span F (Set.range u) from rfl, finrank_span_eq_card hli, Fintype.card_fin]
  have hdimU' : Module.finrank F U' = n - r := by
    rw [show U' = Submodule.span F (Set.range u') from rfl, finrank_span_eq_card hu'_li, Fintype.card_fin]
  have hr_le : r ≤ n := by
    have hle : Module.finrank F (supportedOn U S) ≤ Module.finrank F U :=
      Submodule.finrank_mono (supportedOn_le U S)
    rw [hdimU, ← hr] at hle
    exact hle
  obtain ⟨W', hW'U', hW'eq⟩ := exists_subspace_BU_eq p U'
  let W_lift : Submodule F (Fin m → F) := U ⊓ Submodule.comap projI W'
  have hW_lift_le : W_lift ≤ U := inf_le_left
  let f : W_lift →ₗ[F] (Fin m' → F) := projI.domRestrict W_lift
  have hrange_f : LinearMap.range f = W' := by
    ext v
    simp only [LinearMap.mem_range, f, LinearMap.domRestrict_apply]
    constructor
    · rintro ⟨⟨w, _, hw2⟩, rfl⟩
      exact hw2
    · intro hv
      have hvU' : v ∈ rowSpace (Matrix.of u') := hW'U' hv
      rw [hu'_span, Submodule.mem_map] at hvU'
      rcases hvU' with ⟨w, hwU, rfl⟩
      exact ⟨⟨w, hwU, hv⟩, rfl⟩
  have hker_f : Submodule.map W_lift.subtype (LinearMap.ker f) = supportedOn U S := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.domRestrict_apply,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨w0, hw0U, _⟩, h0, rfl⟩
      refine ⟨hw0U, fun a ha => ?_⟩
      have hja := congrFun h0 (eI.symm ⟨a, ha⟩)
      simpa [projI] using hja
    · intro ⟨hwU, hwS⟩
      have h0 : projI w = 0 := by
        ext j
        exact hwS (eI j).1 (eI j).2
      have hmem : w ∈ W_lift := ⟨hwU, by change projI w ∈ W'; rw [h0]; exact W'.zero_mem⟩
      exact ⟨⟨w, hmem⟩, h0, rfl⟩
  have hfin_ker : Module.finrank F (LinearMap.ker f) = r := by
    rw [hr, ← hker_f]
    have hdom : LinearMap.range (W_lift.subtype.domRestrict (LinearMap.ker f)) =
        Submodule.map W_lift.subtype (LinearMap.ker f) := by
      ext v; simp [Submodule.mem_map]
    rw [← hdom]
    exact (LinearEquiv.ofInjective (W_lift.subtype.domRestrict (LinearMap.ker f))
      (fun a b h => Subtype.ext (Subtype.ext h))).finrank_eq
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange_f, hfin_ker] at hnull
  have hsupp_sub : subspaceSupp W_lift ⊆ S ∪ (subspaceSupp W').image (fun j => (eI j).1) := by
    intro a ha
    rw [Finset.mem_union]
    by_cases haS : a ∈ S
    · exact Or.inl haS
    · right
      rw [Finset.mem_image]
      obtain ⟨w, hw, hwa⟩ := (Finset.mem_filter.mp ha).2
      refine ⟨eI.symm ⟨a, haS⟩, ?_, by simp⟩
      rw [subspaceSupp, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, projI w, hw.2, ?_⟩
      simpa [projI] using hwa
  have hcard_le : (subspaceSupp W_lift).card ≤ S.card + (subspaceSupp W').card := by
    calc (subspaceSupp W_lift).card
        ≤ (S ∪ (subspaceSupp W').image (fun j => (eI j).1)).card := Finset.card_le_card hsupp_sub
      _ ≤ S.card + ((subspaceSupp W').image (fun j => (eI j).1)).card := Finset.card_union_le _ _
      _ ≤ S.card + (subspaceSupp W').card := Nat.add_le_add_left Finset.card_image_le _
  have h1 := BU_le_subspace p hW_lift_le
  rw [hdimU] at h1
  have hsub_eq : n - Module.finrank F W_lift = Module.finrank F U' - Module.finrank F W' := by
    rw [hdimU']; omega
  rw [hsub_eq] at h1
  change BU p U ≤ S.card + BU p U'
  rw [← hW'eq]
  omega

/-- Extend a subspace `L ≤ (Fin n → K)` of dimension `q` to an invertible matrix `P`
    whose first `q` rows are a basis of `L` (so `P * Q = 1` and `Q * P = 1`). -/
lemma exists_matrix_extending_subspace {K : Type*} [Field K] {n : ℕ}
    (L : Submodule K (Fin n → K)) :
    let q := Module.finrank K L
    ∃ (P Q : Matrix (Fin n) (Fin n) K),
      P * Q = 1 ∧ Q * P = 1 ∧
      (∀ k : Fin n, (k : ℕ) < q → (fun i => P k i) ∈ L) ∧
      (∀ v ∈ L, ∃ c : Fin n → K, (∀ k : Fin n, ¬ (k : ℕ) < q → c k = 0) ∧
        v = ∑ k : Fin n, c k • (fun i => P k i)) := by
  intro q
  obtain ⟨L', hcompl⟩ := Submodule.exists_isCompl L
  have hdim_sum : Module.finrank K L + Module.finrank K L' = n := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    rwa [Module.finrank_fin_fun] at h1
  let bL : Module.Basis (Fin q) K L := Module.finBasisOfFinrankEq K L rfl
  let bL' : Module.Basis (Fin (n - q)) K L' :=
    Module.finBasisOfFinrankEq K L' (by omega)
  let e_sum : Fin q ⊕ Fin (n - q) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by omega)))
  let v_fun : Fin n → (Fin n → K) := fun k =>
    match e_sum.symm k with
    | Sum.inl i => (bL i : Fin n → K)
    | Sum.inr j => (bL' j : Fin n → K)
  have hv_li : LinearIndependent K v_fun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) +
        ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K) = 0 := by
      have h1 : ∑ k : Fin n, c k • v_fun k =
          ∑ x : Fin q ⊕ Fin (n - q), c (e_sum x) • v_fun (e_sum x) :=
        (Fintype.sum_equiv e_sum _ _ fun _ => rfl).symm
      rw [h1, Fintype.sum_sum_type] at hc
      simpa [v_fun] using hc
    have hmemL : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) ∈ L :=
      Submodule.sum_mem L fun i _ => Submodule.smul_mem L _ (bL i).2
    have hmemL' : ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K) ∈ L' :=
      Submodule.sum_mem L' fun j _ => Submodule.smul_mem L' _ (bL' j).2
    have hL0 : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) = 0 := by
      have hneg : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) =
          -(∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K)) :=
        eq_neg_of_add_eq_zero_left hsplit
      have hboth : ∑ i : Fin q, c (e_sum (Sum.inl i)) • (bL i : Fin n → K) ∈ L ⊓ L' :=
        ⟨hmemL, hneg ▸ L'.neg_mem hmemL'⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hboth
      exact hboth
    have hL'0 : ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • (bL' j : Fin n → K) = 0 := by
      rw [hL0, zero_add] at hsplit; exact hsplit
    have hcL : ∀ i : Fin q, c (e_sum (Sum.inl i)) = 0 := by
      have hsub : ∑ i : Fin q, c (e_sum (Sum.inl i)) • bL i = 0 :=
        Subtype.ext (by simpa [Submodule.coe_sum] using hL0)
      exact Fintype.linearIndependent_iff.mp bL.linearIndependent _ hsub
    have hcL' : ∀ j : Fin (n - q), c (e_sum (Sum.inr j)) = 0 := by
      have hsub : ∑ j : Fin (n - q), c (e_sum (Sum.inr j)) • bL' j = 0 :=
        Subtype.ext (by simpa [Submodule.coe_sum] using hL'0)
      exact Fintype.linearIndependent_iff.mp bL'.linearIndependent _ hsub
    intro k
    cases h : e_sum.symm k with
    | inl i =>
      have hk : k = e_sum (Sum.inl i) := by rw [← h, Equiv.apply_symm_apply]
      rw [hk]; exact hcL i
    | inr j =>
      have hk : k = e_sum (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
      rw [hk]; exact hcL' j
  let P : Matrix (Fin n) (Fin n) K := Matrix.of v_fun
  -- Invert `P` directly via `LinearEquiv` on `Pᵀ.mulVecLin` (works for all `n`, including `n = 0`!).
  let f : (Fin n → K) →ₗ[K] (Fin n → K) := Pᵀ.mulVecLin
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ k : Fin n, c k • v_fun k = 0 := by
      ext a
      have ha := congrFun hc a
      simpa [f, P, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha
    exact funext (Fintype.linearIndependent_iff.mp hv_li c hsum)
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, LinearMap.injective_iff_surjective.mp hf_inj⟩
  let e_lin : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective f hf_bij
  let Q_T : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => e_lin.symm (Pi.single j 1) i
  have hQ_T_mulVec : ∀ w : Fin n → K, Q_T *ᵥ w = e_lin.symm w := by
    intro w
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : K) := by
      ext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    conv_rhs => rw [hw]
    rw [map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, Q_T, Matrix.of_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e_lin.symm.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hPT_QT : Pᵀ * Q_T = 1 := by
    ext i j
    have h1 : (Pᵀ * Q_T) i j = ((Pᵀ * Q_T) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec_single]
    rw [h1, ← Matrix.mulVec_mulVec, hQ_T_mulVec]
    change e_lin (e_lin.symm (Pi.single j 1)) i = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [e_lin.apply_symm_apply, Matrix.one_apply, Pi.single_apply]
  have hQT_PT : Q_T * Pᵀ = 1 := by
    ext i j
    have h1 : (Q_T * Pᵀ) i j = ((Q_T * Pᵀ) *ᵥ Pi.single j 1) i := by
      simp [Matrix.mulVec_single]
    rw [h1, ← Matrix.mulVec_mulVec, hQ_T_mulVec]
    change e_lin.symm (e_lin (Pi.single j 1)) i = (1 : Matrix (Fin n) (Fin n) K) i j
    rw [e_lin.symm_apply_apply, Matrix.one_apply, Pi.single_apply]
  let Q : Matrix (Fin n) (Fin n) K := Q_Tᵀ
  have hPQ : P * Q = 1 := by
    have h1 := congrArg Matrix.transpose hQT_PT
    simpa [Q, Matrix.transpose_mul] using h1
  have hQP : Q * P = 1 := by
    have h1 := congrArg Matrix.transpose hPT_QT
    simpa [Q, Matrix.transpose_mul] using h1
  refine ⟨P, Q, hPQ, hQP, ?_, ?_⟩
  · intro k hk
    have hsymm : e_sum.symm k = Sum.inl ⟨(k : ℕ), hk⟩ := by
      apply e_sum.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [e_sum, finSumFinEquiv]
    change v_fun k ∈ L
    simp only [v_fun, hsymm]
    exact (bL ⟨(k : ℕ), hk⟩).2
  · intro v hv
    let coeffs : Fin q → K := fun i => bL.repr ⟨v, hv⟩ i
    refine ⟨fun k => if hk : (k : ℕ) < q then coeffs ⟨(k : ℕ), hk⟩ else 0,
      fun k hk => dite_eq_right hk, ?_⟩
    have hrepr := congrArg Subtype.val (bL.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hrepr
    rw [← hrepr]
    have hsum_eq : ∑ k : Fin n,
        (if hk : (k : ℕ) < q then coeffs ⟨(k : ℕ), hk⟩ else 0) • (fun i => P k i) =
        ∑ x : Fin q ⊕ Fin (n - q),
          (if hk : ((e_sum x : Fin n) : ℕ) < q then coeffs ⟨(e_sum x : ℕ), hk⟩ else 0) •
            v_fun (e_sum x) :=
      (Fintype.sum_equiv e_sum _ _ fun _ => rfl).symm
    rw [hsum_eq, Fintype.sum_sum_type]
    have hright0 : ∑ j : Fin (n - q),
        (if hk : ((e_sum (Sum.inr j) : Fin n) : ℕ) < q then
          coeffs ⟨(e_sum (Sum.inr j) : ℕ), hk⟩ else 0) • v_fun (e_sum (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hge : ¬ ((e_sum (Sum.inr j) : Fin n) : ℕ) < q := by
        simp [e_sum, finSumFinEquiv]
      rw [dite_eq_right hge, zero_smul]
    rw [hright0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : ((e_sum (Sum.inl i) : Fin n) : ℕ) < q := by
      simp [e_sum, finSumFinEquiv]
    have hfin : (⟨((e_sum (Sum.inl i) : Fin n) : ℕ), hlt⟩ : Fin q) = i := by
      ext; simp [e_sum, finSumFinEquiv]
    rw [dite_eq_left hlt, hfin]
    simp only [v_fun, Equiv.symm_apply_apply, coeffs]

end Prop7Helpers

/-! ### Proposition 7: The first nonzero weight -/

/-- **Proposition 7** (Section 6): Over any field `K` of odd prime characteristic `p`,
    for any `n` linearly independent linear forms `u₁, ..., uₙ` spanning `U ≤ A₁`:
    1. `H^h(C) = 0` for all `h < B(U)`.
    2. `H^h(C₀) = 0` for all `h < B(U) - p n`. -/
theorem proposition7.{u} {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∀ (n : ℕ) {K : Type u} [Field K] [CharP K p] {m : ℕ}
      (u : Fin n → Fin m → K),
      LinearIndependent K u →
      (∀ h : ℤ, h < (BU p (rowSpace (Matrix.of u)) : ℤ) →
        CohomVanishes p
          (ExtMod.koszulDiff p
            (fun i a => MvPolynomial.C (u i a))
            (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))) h) ∧
      (∀ h : ℤ, h < (BU p (rowSpace (Matrix.of u)) : ℤ) - (p : ℤ) * (n : ℤ) →
        CohomVanishes p
          (ExtMod.koszulDiff p u (fun _ => (0 : K))) h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  intro K _ _ m u hli
  have hPart1 : ∀ h : ℤ, h < (BU p (rowSpace (Matrix.of u)) : ℤ) →
      CohomVanishes p
        (ExtMod.koszulDiff p
          (fun i a => MvPolynomial.C (u i a))
          (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))) h := by
    let U := rowSpace (Matrix.of u)
    let D := ExtMod.koszulDiff p
      (fun i a => MvPolynomial.C (u i a))
      (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) K))
    have hdimU : Module.finrank K U = n := by
      rw [show U = Submodule.span K (Set.range u) from rfl, finrank_span_eq_card hli, Fintype.card_fin]
    have hneg_van : ∀ h : ℤ, h < 0 → CohomVanishes p D h := by
      intro h hh x hx
      have hx0 : x = 0 := by
        funext ⟨S, I⟩
        apply hx.1 S I
        unfold ExtMod.elemWeight
        have h1 : (0 : ℤ) ≤ (p : ℤ) - 2 := by omega
        have h2 : (0 : ℤ) ≤ 2 * (S.card : ℤ) + ((p : ℤ) - 2) * (I.card : ℤ) := by
          nlinarith [Nat.cast_nonneg (α := ℤ) S.card, Nat.cast_nonneg (α := ℤ) I.card]
        omega
      rw [hx0]
      exact IsBoundary.zero
    intro h_target hh_target
    by_contra hnot_van
    have hbad_nonneg : 0 ≤ h_target := by
      by_contra hlt
      push Not at hlt
      exact hnot_van (hneg_van h_target hlt)
    have hex_nat : ∃ k : ℕ, HasNonzeroCohom p D (k : ℤ) := by
      refine ⟨h_target.toNat, ?_⟩
      rw [Int.toNat_of_nonneg hbad_nonneg]
      exact (not_cohomVanishes_iff p D h_target).mp hnot_van
    let h₀ : ℕ := Nat.find hex_nat
    have hh₀_nz : HasNonzeroCohom p D (h₀ : ℤ) := Nat.find_spec hex_nat
    have hh₀_lt : (h₀ : ℤ) < (BU p U : ℤ) := by
      have hle : h₀ ≤ h_target.toNat := Nat.find_min' hex_nat (by
        rw [Int.toNat_of_nonneg hbad_nonneg]
        exact (not_cohomVanishes_iff p D h_target).mp hnot_van)
      have hleZ : (h₀ : ℤ) ≤ h_target := by
        have h1 : (h₀ : ℤ) ≤ (h_target.toNat : ℤ) := by exact_mod_cast hle
        rwa [Int.toNat_of_nonneg hbad_nonneg] at h1
      exact lt_of_le_of_lt hleZ hh_target
    have hh₀_min : ∀ h < (h₀ : ℤ), CohomVanishes p D h := by
      intro h hh
      by_cases hneg : h < 0
      · exact hneg_van h hneg
      · push Not at hneg
        by_contra hnv
        have hlt_nat : h.toNat < h₀ := by
          have h1 : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hneg
          omega
        exact Nat.find_min hex_nat hlt_nat (by
          rw [Int.toNat_of_nonneg hneg]
          exact (not_cohomVanishes_iff p D h).mp hnv)
    let l : Fin m → MvPolynomial (Fin n) K :=
      fun a => ∑ i : Fin n, MvPolynomial.C ((u i a) ^ p) * MvPolynomial.X i
    let killSet : ExtMod (MvPolynomial (Fin n) K) m n → Finset (Fin m) :=
      fun z => Finset.univ.filter fun a => IsBoundary p D (h₀ : ℤ) (l a • z)
    let sizes : Finset ℕ := (Finset.range (m + 1)).filter fun k =>
      ∃ z, IsCycle p D (h₀ : ℤ) z ∧ ¬ IsBoundary p D (h₀ : ℤ) z ∧ (killSet z).card = k
    have hsizes_ne : sizes.Nonempty := by
      rcases hh₀_nz with ⟨z₀, hz₀_cyc, hz₀_nb⟩
      refine ⟨(killSet z₀).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, z₀, hz₀_cyc, hz₀_nb, rfl⟩⟩
      have hle : (killSet z₀).card ≤ m :=
        (Finset.card_le_univ _).trans (by simp)
      omega
    let kmax : ℕ := sizes.max' hsizes_ne
    have hkmax_mem : kmax ∈ sizes := Finset.max'_mem sizes hsizes_ne
    obtain ⟨z, hz_cyc, hz_nb, hz_card⟩ := (Finset.mem_filter.mp hkmax_mem).2
    have hz_max : ∀ y, IsCycle p D (h₀ : ℤ) y → ¬ IsBoundary p D (h₀ : ℤ) y →
        (killSet y).card ≤ (killSet z).card := by
      intro y hy_cyc hy_nb
      rw [hz_card]
      refine Finset.le_max' sizes (killSet y).card (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, y, hy_cyc, hy_nb, rfl⟩)
      have hle : (killSet y).card ≤ m := (Finset.card_le_univ _).trans (by simp)
      omega
    let I : Finset (Fin m) := killSet z
    let S : Finset (Fin m) := Finset.univ \ I
    let W := supportedOn U S
    let r : ℕ := Module.finrank K W
    let lVec : Fin m → (Fin n → K) := fun a i => (u i a) ^ p
    let L_span : Submodule K (Fin n → K) := Submodule.span K (lVec '' (I : Set (Fin m)))
    have hdimL : Module.finrank K L_span = n - r := by
      let M_I : Matrix (Fin n) (Fin m) K :=
        Matrix.of fun i a => if a ∈ S then 0 else u i a
      have hnull := finrank_supportedOn_rowSpace (Matrix.of u) hli S
      simp only [Matrix.of_apply] at hnull
      have hrank_M_I : M_I.rank = n - r := by
        change Module.finrank K W + M_I.rank = n at hnull
        change M_I.rank = n - Module.finrank K W
        omega
      have : Fact p.Prime := ⟨hp⟩
      let frob : K →+* K :=
        { toFun := fun x => x ^ p
          map_one' := one_pow p
          map_mul' := fun x y => mul_pow x y p
          map_zero' := zero_pow hp.ne_zero
          map_add' := fun x y => add_pow_char x y p }
      have hrank_frob : (M_I.map frob).rank = n - r := by
        rw [matrix_rank_map_eq frob M_I, hrank_M_I]
      have hspan_eq : rowSpace (M_I.map frob)ᵀ = L_span := by
        apply le_antisymm
        · rw [rowSpace, Submodule.span_le]
          rintro _ ⟨a, rfl⟩
          change (fun i => frob (M_I i a)) ∈ L_span
          by_cases haS : a ∈ S
          · have h0 : (fun i => frob (M_I i a)) = 0 := by
              ext i; simp [M_I, haS]
            rw [h0]; exact L_span.zero_mem
          · have haI : a ∈ I := by
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at haS
              exact not_not.mp haS
            have heq : (fun i => frob (M_I i a)) = lVec a := by
              ext i; simp [M_I, haS, frob, lVec]
            rw [heq]
            exact Submodule.subset_span ⟨a, haI, rfl⟩
        · rw [Submodule.span_le]
          rintro _ ⟨a, haI, rfl⟩
          have haS : a ∉ S := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
            exact haI
          have heq : lVec a = (fun i => ((M_I.map frob)ᵀ) a i) := by
            ext i; simp [M_I, haS, frob, lVec]
          rw [heq]
          exact Submodule.subset_span ⟨a, rfl⟩
      rw [← hspan_eq, finrank_rowSpace, Matrix.rank_transpose, hrank_frob]
    have hr_le : r ≤ n := by
      have hle : Module.finrank K W ≤ Module.finrank K U := Submodule.finrank_mono (supportedOn_le U S)
      rw [hdimU] at hle
      exact hle
    let q : ℕ := n - r
    have hqr : q + r = n := Nat.sub_add_cancel hr_le
    obtain ⟨P, Q, hPQ, hQP, hP_mem, hP_span⟩ := exists_matrix_extending_subspace L_span
    have hP_mem' : ∀ k : Fin n, (k : ℕ) < q → (fun i => P k i) ∈ L_span := by
      intro k hk; exact hP_mem k (by rwa [hdimL])
    have hP_span' : ∀ v ∈ L_span, ∃ c : Fin n → K, (∀ k : Fin n, ¬ (k : ℕ) < q → c k = 0) ∧
        v = ∑ k : Fin n, c k • (fun i => P k i) := by
      intro v hv
      obtain ⟨c, hc0, hceq⟩ := hP_span v hv
      exact ⟨c, fun k hk => hc0 k (by rwa [hdimL]), hceq⟩
    let Φ₀ : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin n) K :=
      mvPolyLinearEquiv P Q hPQ hQP
    let e_qr : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin (q + r)) K :=
      renameRingEquiv K (finCongr hqr.symm)
    let Φ : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin (q + r)) K := Φ₀.trans e_qr
    let τ_Φ : Fin n → MvPolynomial (Fin (q + r)) K := fun i => Φ (MvPolynomial.X i)
    have hΦ_C : ∀ c : K, Φ (MvPolynomial.C c) = MvPolynomial.C c := by
      intro c; simp [Φ, Φ₀, e_qr]
    have hτ_Φ_homog : ∀ i : Fin n, IsPolyHomog 1 (τ_Φ i) := by
      intro i
      simp only [τ_Φ, Φ, Φ₀, e_qr, RingEquiv.trans_apply, mvPolyLinearEquiv_X,
        map_sum, map_mul, renameRingEquiv_C, renameRingEquiv_X]
      exact isPolyHomog_sum Finset.univ _ fun j _ => isPolyHomog_C_mul_X _ _
    let D_Φ := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a)) τ_Φ
    have hu_Φ : (fun i a => Φ (MvPolynomial.C (u i a))) = fun i a => MvPolynomial.C (u i a) := by
      funext i a; exact hΦ_C (u i a)
    let z_Φ : ExtMod (MvPolynomial (Fin (q + r)) K) m n := ExtMod.mapExt Φ.toRingHom z
    have hz_Φ_cyc : IsCycle p D_Φ (h₀ : ℤ) z_Φ := by
      have h1 := (isCycle_mapExt_equiv_iff Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
        (x := z)).mpr hz_cyc
      simpa only [hu_Φ] using h1
    have hz_Φ_nb : ¬ IsBoundary p D_Φ (h₀ : ℤ) z_Φ := by
      intro hb
      apply hz_nb
      exact (isBoundary_mapExt_equiv_iff Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
        (x := z)).mp (by simpa only [hu_Φ] using hb)
    have hvan_Φ : ∀ h' < (h₀ : ℤ), CohomVanishes p D_Φ h' := by
      intro h' hh'
      have h1 := (cohomVanishes_mapExt_equiv_iff Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := h')).mpr (hh₀_min h' hh')
      simpa only [hu_Φ] using h1
    have hbdry_Φ_iff : ∀ f : MvPolynomial (Fin n) K,
        IsBoundary p D_Φ (h₀ : ℤ) (Φ f • z_Φ) ↔ IsBoundary p D (h₀ : ℤ) (f • z) := by
      intro f
      have h1 := isBoundary_mapExt_equiv_iff Φ (p := p)
        (u := fun i a => MvPolynomial.C (u i a)) (τ := MvPolynomial.X) (h := (h₀ : ℤ))
        (x := f • z)
      rw [ExtMod.mapExt_smul] at h1
      have h2 : Φ.toRingHom f = Φ f := rfl
      rw [h2, hu_Φ] at h1
      exact h1
    have hL_span_kill : ∀ v ∈ L_span,
        IsBoundary p D (h₀ : ℤ) ((∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i) • z) := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨a, haI, rfl⟩
        exact (Finset.mem_filter.mp haI).2
      · simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, zero_smul]
        exact IsBoundary.zero
      · intro x y _ _ hx hy
        have hadd : (∑ i : Fin n, MvPolynomial.C ((x + y) i) * MvPolynomial.X i) =
            (∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i) +
            (∑ i : Fin n, MvPolynomial.C (y i) * MvPolynomial.X i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
        rw [hadd, add_smul]
        exact hx.add hy
      · intro c x _ hx
        have hsmul : (∑ i : Fin n, MvPolynomial.C ((c • x) i) * MvPolynomial.X i) =
            MvPolynomial.C c * (∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
        rw [hsmul, mul_smul]
        exact hx.smul _
    have hkill_Φ : ∀ k : Fin (q + r), (k : ℕ) < q →
        IsBoundary p D_Φ (h₀ : ℤ) ((MvPolynomial.X k : MvPolynomial (Fin (q + r)) K) • z_Φ) := by
      intro k hk
      let k' : Fin n := finCongr hqr k
      have hk' : (k' : ℕ) < q := hk
      have hX_eq : (MvPolynomial.X k : MvPolynomial (Fin (q + r)) K) =
          Φ (∑ i : Fin n, MvPolynomial.C (P k' i) * MvPolynomial.X i) := by
        simp only [Φ, RingEquiv.trans_apply, Φ₀, mvPolyLinearEquiv_linForm, e_qr, renameRingEquiv_X]
        congr 1
      rw [hX_eq, hbdry_Φ_iff]
      exact hL_span_kill (fun i => P k' i) (hP_mem' k' hk')
    have hdrop_I_zero : ∀ a ∈ I, evalDropHom K q r (Φ (l a)) = 0 := by
      intro a haI
      have hmem : lVec a ∈ L_span := Submodule.subset_span ⟨a, haI, rfl⟩
      obtain ⟨c, hc0, hceq⟩ := hP_span' (lVec a) hmem
      have hla_eq : l a = ∑ k : Fin n, MvPolynomial.C (c k) *
          (∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i) := by
        simp only [l, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi := congrFun hceq i
        simp only [lVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
        rw [hi, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]
      rw [hla_eq, map_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_mul, map_mul, hΦ_C, evalDropHom_C]
      by_cases hkq : (k : ℕ) < q
      · have hΦk : Φ (∑ i : Fin n, MvPolynomial.C (P k i) * MvPolynomial.X i) =
            MvPolynomial.X (finCongr hqr.symm k) := by
          simp only [Φ, RingEquiv.trans_apply, Φ₀, mvPolyLinearEquiv_linForm, e_qr, renameRingEquiv_X]
        rw [hΦk, evalDropHom_X_lt K q r _ hkq, mul_zero]
      · rw [hc0 k hkq, map_zero, zero_mul]
    by_cases hS_empty : S = ∅
    · -- CASE 1: `S = ∅` (all parameters cut out, `r = 0`, `q = n`).
      have hr0 : r = 0 := by
        change Module.finrank K (supportedOn U S) = 0
        rw [hS_empty]
        have hbot : supportedOn U (∅ : Finset (Fin m)) = ⊥ := by
          ext v; simp only [Submodule.mem_bot]
          constructor
          · intro hv; ext a; exact hv.2 a (Finset.notMem_empty a)
          · rintro rfl; exact ⟨U.zero_mem, fun _ _ => rfl⟩
        rw [hbot, finrank_bot]
      have hqn : q = n := by omega
      obtain ⟨j₀, hz'_cyc, hz'_j, hz'_nb, hz'_kill⟩ :=
        exists_jDeg_cycle_of_not_boundary u τ_Φ hτ_Φ_homog hz_Φ_cyc hz_Φ_nb
      let z' := jProj j₀ z_Φ
      have hkill_z' : ∀ k : Fin (q + r), (k : ℕ) < q →
          IsBoundary p D_Φ (h₀ : ℤ) ((MvPolynomial.X k : MvPolynomial (Fin (q + r)) K) • z') := by
        intro k hk
        exact hz'_kill (MvPolynomial.X k) (IsPolyHomog.X k) (hkill_Φ k hk)
      obtain ⟨w_bar, hw_bar_cyc, hw_bar_j, hw_bar_ann⟩ :=
        evalDropHom_connecting_lift_jDeg hp u q r j₀ τ_Φ hτ_Φ_homog (h₀ : ℤ) z'
          hz'_j hvan_Φ hz'_cyc hkill_z'
      have hw_bar_nb : ¬ IsBoundary p
          (ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a))
            (fun i => evalDropHom K q r (τ_Φ i))) ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar := by
        have h1 := hw_bar_ann 1
        rw [map_one, one_smul, one_smul] at h1
        exact fun hb => hz'_nb (h1.mp hb)
      have hw_bar_ne : w_bar ≠ 0 := by
        intro h0
        apply hw_bar_nb
        rw [h0]
        exact IsBoundary.zero
      let e_r0 : MvPolynomial (Fin r) K ≃+* MvPolynomial (Fin 0) K :=
        renameRingEquiv K (finCongr hr0)
      let w0 : ExtMod (MvPolynomial (Fin 0) K) m n := ExtMod.mapExt e_r0.toRingHom w_bar
      have hw0_ne : w0 ≠ 0 := by
        intro h0
        apply hw_bar_ne
        funext idx
        have hq := congrFun h0 idx
        simp only [w0, ExtMod.mapExt_apply, Pi.zero_apply] at hq
        exact e_r0.injective (by simpa using hq)
      have hw0_wt : ExtMod.IsWeight p ((h₀ : ℤ) - (p : ℤ) * (n : ℤ)) w0 := by
        have h1 := ExtMod.mapExt_isWeight e_r0.toRingHom hw_bar_cyc.1
        rwa [hqn] at h1
      have hw0_j : IsJDeg (j₀ + n) w0 := by
        have h1 := renameRingEquiv_isJDeg (finCongr hr0) hw_bar_j
        rwa [hqn] at h1
      have hj_le : j₀ + n ≤ n := (fin0_isJDeg_bound hw0_j hw0_ne).1
      have hj0 : j₀ = 0 := by omega
      rw [hj0, zero_add] at hw0_j
      have hwt_ge : ((p : ℤ) - 2) * (n : ℤ) ≤ (h₀ : ℤ) - (p : ℤ) * (n : ℤ) :=
        fin0_isJDeg_weight_ge hw0_j hw0_wt hw0_ne
      have hBU_le : BU p U ≤ 2 * (p - 1) * n := by
        simpa only [hdimU] using BU_le_top p U
      have hBU_leZ : (BU p U : ℤ) ≤ 2 * ((p : ℤ) - 1) * (n : ℤ) := by
        have h1 : (BU p U : ℤ) ≤ ((2 * (p - 1) * n : ℕ) : ℤ) := by exact_mod_cast hBU_le
        have h2 : ((2 * (p - 1) * n : ℕ) : ℤ) = 2 * ((p : ℤ) - 1) * (n : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.one_le]; push_cast; ring
        linarith
      linarith
    · -- CASE 2: `S.Nonempty` (some parameter remains).
      have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      obtain ⟨w_bar, hw_bar_cyc, hw_bar_ann⟩ :=
        evalDropHom_connecting_lift hp u q r τ_Φ (h₀ : ℤ) z_Φ hvan_Φ hz_Φ_cyc hkill_Φ
      let D_bar := ExtMod.koszulDiff p (fun i a => MvPolynomial.C (u i a))
        (fun i => evalDropHom K q r (τ_Φ i))
      let f_orig : MvPolynomial (Fin n) K := ∏ a ∈ S, l a
      let f_bar : MvPolynomial (Fin r) K := evalDropHom K q r (Φ f_orig)
      have hf_not_mem : ∀ k : ℕ, f_bar ^ k ∉ cohomAnn p D_bar ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar := by
        intro k hk
        rw [mem_cohomAnn] at hk
        have h1 : f_bar ^ k = evalDropHom K q r (Φ (f_orig ^ k)) := by
          simp [f_bar]
        rw [h1, hw_bar_ann, hbdry_Φ_iff] at hk
        let L_list : List (Fin m) := (List.replicate k S.toList).flatten
        have hL_mem : ∀ a ∈ L_list, a ∈ S := by
          intro a ha
          simp only [L_list, List.mem_flatten, List.mem_replicate] at ha
          rcases ha with ⟨t, ⟨_, rfl⟩, hat⟩
          exact Finset.mem_toList.mp hat
        have hL_prod : (L_list.map l).prod = f_orig ^ k := by
          simp only [L_list, List.map_flatten, List.prod_flatten, List.map_replicate,
            List.prod_replicate]
          congr 1
          change (S.toList.map l).prod = ∏ a ∈ S, l a
          rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
          rfl
        rw [← hL_prod] at hk
        obtain ⟨a₀, y, ha₀S, hy_cyc, hy_nb, hy_ann, ha₀_kill⟩ :=
          exists_step_annihilated D (h₀ : ℤ) l z hz_cyc hz_nb S L_list hL_mem hk
        have hsub : I ⊆ killSet y := by
          intro a haI
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ a, hy_ann (Finset.mem_filter.mp haI).2⟩
        have ha₀_not_I : a₀ ∉ I := (Finset.mem_sdiff.mp ha₀S).2
        have ha₀_in_y : a₀ ∈ killSet y := Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀_kill⟩
        have hssub : I ⊂ killSet y := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => ha₀_not_I (heq ▸ ha₀_in_y)⟩
        have hlt := Finset.card_lt_card hssub
        have hle : (killSet y).card ≤ I.card := hz_max y hy_cyc hy_nb
        omega
      obtain ⟨P, hP_prime, hAnn_le, hf_notP⟩ :=
        exists_prime_of_pow_not_mem (cohomAnn p D_bar ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar) f_bar hf_not_mem
      have : P.IsPrime := hP_prime
      let _ : CharP (MvPolynomial (Fin r) K) p := mvPoly_charP
      have hres_nz := lemma4_prime_fiber hp hp2
        (fun i a => MvPolynomial.C (u i a)) (fun i => evalDropHom K q r (τ_Φ i))
        ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) w_bar hw_bar_cyc P hAnn_le
      let L_res := IsLocalRing.ResidueField (Localization.AtPrime P)
      let ψ_res : MvPolynomial (Fin r) K →+* L_res :=
        (IsLocalRing.residue (Localization.AtPrime P)).comp
          (algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P))
      let L' : Type u := AlgebraicClosure L_res
      let ι_alg : L_res →+* L' := algebraMap L_res L'
      let ψ_r : MvPolynomial (Fin r) K →+* L' := ι_alg.comp ψ_res
      let ψ_full : MvPolynomial (Fin n) K →+* L' :=
        ψ_r.comp ((evalDropHom K q r).comp Φ.toRingHom)
      let φ_K : K →+* L' := ψ_full.comp MvPolynomial.C
      let u_ext : Fin n → Fin m → L' := fun i a => φ_K (u i a)
      let lam : Fin n → L' := fun i => ψ_full (MvPolynomial.X i)
      let _ : CharP L' p :=
        ⟨fun k => by
          rw [← map_natCast φ_K, map_eq_zero_iff φ_K φ_K.injective, CharP.cast_eq_zero_iff K p k]⟩
      have hL'_nz : HasNonzeroCohom p (ExtMod.koszulDiff p u_ext lam)
          ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) := by
        have h1 := hasNonzeroCohom_field_ext ι_alg hres_nz
        have hu_eq : (fun i a => ι_alg (ψ_res (MvPolynomial.C (u i a)))) = u_ext := by
          ext i a
          simp only [u_ext, φ_K, ψ_full, ψ_r, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
            RingHom.coe_coe, hΦ_C, evalDropHom_C]
        have hτ_eq : (fun i => ι_alg (ψ_res (evalDropHom K q r (τ_Φ i)))) = lam := by
          ext i; rfl
        rwa [hu_eq, hτ_eq] at h1
      have hψ_I : ∀ a ∈ I, ψ_full (l a) = 0 := by
        intro a haI
        simp only [ψ_full, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          hdrop_I_zero a haI, map_zero]
      have hψ_f_ne : ψ_full f_orig ≠ 0 := by
        change ι_alg (ψ_res f_bar) ≠ 0
        intro h0
        have hres0 : ψ_res f_bar = 0 := ι_alg.injective (by rwa [map_zero])
        have hmem_max : algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P) f_bar ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime P) :=
          (IsLocalRing.residue_eq_zero_iff _).mp hres0
        have hnot_unit : ¬ IsUnit (algebraMap (MvPolynomial (Fin r) K) (Localization.AtPrime P) f_bar) :=
          (IsLocalRing.mem_maximalIdeal _).mp hmem_max
        exact hnot_unit (IsLocalization.map_units (Localization.AtPrime P) (⟨f_bar, hf_notP⟩ : P.primeCompl))
      have hψ_S : ∀ a ∈ S, ψ_full (l a) ≠ 0 := by
        intro a haS h0
        apply hψ_f_ne
        simp only [f_orig, map_prod]
        exact Finset.prod_eq_zero haS h0
      have hroot : ∀ i : Fin n, ∃ β : L', β ^ p = lam i :=
        fun i => exists_pth_root_algClosed hp (lam i)
      let β : Fin n → L' := fun i => Classical.choose (hroot i)
      have hβ_pow : ∀ i : Fin n, (β i) ^ p = lam i :=
        fun i => Classical.choose_spec (hroot i)
      let L_vec : Fin m → L' := fun a => ∑ i : Fin n, β i * u_ext i a
      have hL_pow : ∀ a : Fin m, (L_vec a) ^ p = ψ_full (l a) := by
        intro a
        rw [show L_vec a = ∑ i : Fin n, β i * u_ext i a from rfl, finset_sum_pow_char hp]
        simp only [l, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, hβ_pow i, mul_comm]
        rfl
      have hS_eq : S = vecSupp L_vec := by
        ext a
        simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro haS h0
          apply hψ_S a haS
          rw [← hL_pow a, h0, zero_pow hp.ne_zero]
        · intro hne
          by_contra haS
          have haI : a ∈ I := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and] at haS
            exact not_not.mp haS
          have hpow0 : (L_vec a) ^ p = 0 := by rw [hL_pow a, hψ_I a haI]
          exact hne (eq_zero_of_pow_eq_zero hpow0)
      have hβ_ne : ∃ i : Fin n, β i ≠ 0 := by
        rcases hS_ne with ⟨a, haS⟩
        rw [hS_eq, vecSupp, Finset.mem_filter] at haS
        by_contra hall
        push Not at hall
        apply haS.2
        simp [L_vec, hall]
      have hu_ext_li : LinearIndependent L' u_ext := by
        have h1 := linearIndependent_rows_map φ_K (Matrix.of u) hli
        simpa only [Matrix.map_apply, Matrix.of_apply] using h1
      have hr_ext : r = Module.finrank L' (supportedOn (rowSpace (Matrix.of u_ext)) S) := by
        have h1 := finrank_supportedOn_rowSpace (Matrix.of u) hli S
        have h2 := finrank_supportedOn_rowSpace (Matrix.of u_ext) hu_ext_li S
        simp only [Matrix.of_apply] at h1 h2
        have hM_eq : (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : L') else u_ext i a) =
            (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : K) else u i a).map φ_K := by
          ext i a; simp only [Matrix.of_apply, Matrix.map_apply, u_ext]; split_ifs <;> simp
        rw [hM_eq, matrix_rank_map_eq] at h2
        change Module.finrank K (supportedOn (rowSpace (Matrix.of u)) S) = _
        omega
      have hr_pos : 1 ≤ r := by
        have hL_mem : L_vec ∈ supportedOn (rowSpace (Matrix.of u_ext)) S := by
          refine ⟨?_, fun a haS => ?_⟩
          · have hlin : L_vec = ∑ i : Fin n, β i • u_ext i := by
              ext a; simp [L_vec]
            rw [hlin]
            exact Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          · by_contra hne
            exact haS (hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
        have hL_ne0 : L_vec ≠ 0 := by
          rcases hS_ne with ⟨a, haS⟩
          rw [hS_eq, vecSupp, Finset.mem_filter] at haS
          intro h0; exact haS.2 (congrFun h0 a)
        have hne_bot : supportedOn (rowSpace (Matrix.of u_ext)) S ≠ ⊥ := by
          intro hbot; rw [hbot, Submodule.mem_bot] at hL_mem; exact hL_ne0 hL_mem
        have hne0 : Module.finrank L' (supportedOn (rowSpace (Matrix.of u_ext)) S) ≠ 0 :=
          fun hz => hne_bot (Submodule.finrank_eq_zero.mp hz)
        omega
      let m' : ℕ := Fintype.card {a : Fin m // a ∉ S}
      let eI : Fin m' ≃ {a : Fin m // a ∉ S} := (Fintype.equivFin {a : Fin m // a ∉ S}).symm
      let projI : (Fin m → L') →ₗ[L'] (Fin m' → L') :=
        { toFun := fun v j => v (eI j).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let U_ext := rowSpace (Matrix.of u_ext)
      let U' := Submodule.map projI U_ext
      have hdimU_ext : Module.finrank L' U_ext = n := by
        rw [show U_ext = Submodule.span L' (Set.range u_ext) from rfl,
            finrank_span_eq_card hu_ext_li, Fintype.card_fin]
      have hdimU' : Module.finrank L' U' = n - r := by
        let g : U_ext →ₗ[L'] (Fin m' → L') := projI.domRestrict U_ext
        have hrg : LinearMap.range g = U' := by
          ext v; simp [g, U', Submodule.mem_map]
        have hkg : Submodule.map U_ext.subtype (LinearMap.ker g) = supportedOn U_ext S := by
          ext v
          simp only [Submodule.mem_map, LinearMap.mem_ker, g, LinearMap.domRestrict_apply,
            Submodule.coe_subtype]
          constructor
          · rintro ⟨⟨w, hwU⟩, hw0, rfl⟩
            refine ⟨hwU, fun a ha => ?_⟩
            have := congrFun hw0 (eI.symm ⟨a, ha⟩)
            simpa [projI] using this
          · intro ⟨hwU, hwS⟩
            refine ⟨⟨v, hwU⟩, ?_, rfl⟩
            ext j; exact hwS (eI j).1 (eI j).2
        have hfin_k : Module.finrank L' (LinearMap.ker g) = Module.finrank L' (supportedOn U_ext S) := by
          rw [← hkg]
          have hdom : LinearMap.range (U_ext.subtype.domRestrict (LinearMap.ker g)) =
              Submodule.map U_ext.subtype (LinearMap.ker g) := by
            ext v; simp [Submodule.mem_map]
          rw [← hdom]
          exact (LinearEquiv.ofInjective (U_ext.subtype.domRestrict (LinearMap.ker g))
            (fun a b h => Subtype.ext (Subtype.ext h))).finrank_eq
        have hnull := LinearMap.finrank_range_add_finrank_ker g
        rw [hrg, hfin_k, ← hr_ext, hdimU_ext] at hnull
        omega
      let bU' : Module.Basis (Fin (n - r)) L' U' := Module.finBasisOfFinrankEq L' U' hdimU'
      let u' : Fin (n - r) → Fin m' → L' := fun k => (bU' k : Fin m' → L')
      have hu'_li : LinearIndependent L' u' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsub : ∑ k : Fin (n - r), c k • bU' k = 0 :=
          Subtype.ext (by simpa [Submodule.coe_sum, u'] using hc)
        exact Fintype.linearIndependent_iff.mp bU'.linearIndependent c hsub
      have hu'_span : rowSpace (Matrix.of u') = U' := by
        apply le_antisymm
        · rw [rowSpace, Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          exact (bU' k).2
        · intro v hv
          have hr := congrArg Subtype.val (bU'.sum_repr ⟨v, hv⟩)
          simp only [Submodule.coe_sum, SetLike.val_smul] at hr
          rw [← hr]
          exact Submodule.sum_mem _ fun k _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hnr_lt : n - r < n := by omega
      have hIH_C0 := (ih (n - r) hnr_lt u' hu'_li).2
      have hL6 := lemma6_fiber hp hp2 u_ext hu_ext_li β hβ_ne S hS_eq hr_ext eI u' hu'_li hu'_span
        ((BU p (rowSpace (Matrix.of u')) : ℤ) - (p : ℤ) * ((n - r : ℕ) : ℤ)) hIH_C0
      have hL'_nz' : HasNonzeroCohom p (ExtMod.koszulDiff p u_ext (fun i => (β i) ^ p))
          ((h₀ : ℤ) - (p : ℤ) * (q : ℤ)) := by
        have hlam_eq : (fun i => (β i) ^ p) = lam := funext hβ_pow
        rwa [hlam_eq]
      have hge : (S.card : ℤ) + ((BU p (rowSpace (Matrix.of u')) : ℤ) - (p : ℤ) * ((n - r : ℕ) : ℤ)) ≤
          (h₀ : ℤ) - (p : ℤ) * (q : ℤ) := by
        by_contra hlt
        push Not at hlt
        exact (not_cohomVanishes_iff _ _ _).mpr hL'_nz' (hL6 _ hlt)
      have hBU_ext : BU p U_ext = BU p U := by
        have hM : Matrix.of u_ext = (Matrix.of u).map φ_K := rfl
        rw [show U_ext = rowSpace (Matrix.of u_ext) from rfl, hM]
        exact BU_rowSpace_map_eq φ_K p (Matrix.of u) hli
      have hBU_le : BU p U ≤ S.card + BU p (rowSpace (Matrix.of u')) := by
        rw [← hBU_ext]
        exact BU_le_card_add_BU_proj u_ext hu_ext_li S hr_ext eI u' hu'_li hu'_span
      have hBU_leZ : (BU p U : ℤ) ≤ (S.card : ℤ) + (BU p (rowSpace (Matrix.of u')) : ℤ) := by
        exact_mod_cast hBU_le
      have hq_eq : ((n - r : ℕ) : ℤ) = (q : ℤ) := rfl
      rw [hq_eq] at hge
      linarith
  exact ⟨hPart1, cohomVanishes_C0_of_C hp u (BU p (rowSpace (Matrix.of u)) : ℤ) hPart1⟩

end AdditiveBases
