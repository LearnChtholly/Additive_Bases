module

/-
  AdditiveBases/SqZeroAlg.lean
  The commutative square-zero algebra A_m(R) = R[x_1, ..., x_m] / (x_1^2, ..., x_m^2),
  modeled directly as finite R-valued functions on squarefree monomials `Finset (Fin m)`.
  Includes:
  - `CommRing`, `Algebra R`, base-change `map`, homogeneity
  - Linear forms `linForm v`, power formula `(linForm v)^k`, and `(linForm v)^p = 0` in char p
  - Universal squarefree coefficient bridge `toSqZero` from `MvPolynomial (Fin m) R`
  - Subspace support, the invariant `B(U)`, equivalence with support condition (1),
    and invariance of `B(U)` under arbitrary field extensions.
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

open scoped BigOperators Classical Matrix

namespace AdditiveBases

/-- The commutative algebra `R[x_1, ..., x_m] / (x_1^2, ..., x_m^2)` represented by
    coefficients on squarefree monomials `S : Finset (Fin m)`. -/
@[ext]
structure SqZeroAlg (R : Type*) (m : ℕ) where
  coeff : Finset (Fin m) → R

namespace SqZeroAlg

section CommRing

variable {R : Type*} [CommRing R] {m : ℕ}

instance : Zero (SqZeroAlg R m) := ⟨⟨fun _ => 0⟩⟩
instance : One (SqZeroAlg R m) := ⟨⟨fun S => if S = ∅ then 1 else 0⟩⟩
instance : Add (SqZeroAlg R m) := ⟨fun a b => ⟨fun S => a.coeff S + b.coeff S⟩⟩
instance : Neg (SqZeroAlg R m) := ⟨fun a => ⟨fun S => -a.coeff S⟩⟩
instance : Sub (SqZeroAlg R m) := ⟨fun a b => ⟨fun S => a.coeff S - b.coeff S⟩⟩
instance : SMul R (SqZeroAlg R m) := ⟨fun r a => ⟨fun S => r * a.coeff S⟩⟩
instance : Mul (SqZeroAlg R m) :=
  ⟨fun a b => ⟨fun S => ∑ I ∈ S.powerset, a.coeff I * b.coeff (S \ I)⟩⟩

@[simp] lemma zero_coeff (S : Finset (Fin m)) : (0 : SqZeroAlg R m).coeff S = 0 := rfl
@[simp] lemma one_coeff (S : Finset (Fin m)) :
    (1 : SqZeroAlg R m).coeff S = if S = ∅ then 1 else 0 := rfl
@[simp] lemma add_coeff (a b : SqZeroAlg R m) (S : Finset (Fin m)) :
    (a + b).coeff S = a.coeff S + b.coeff S := rfl
@[simp] lemma neg_coeff (a : SqZeroAlg R m) (S : Finset (Fin m)) :
    (-a).coeff S = -a.coeff S := rfl
@[simp] lemma sub_coeff (a b : SqZeroAlg R m) (S : Finset (Fin m)) :
    (a - b).coeff S = a.coeff S - b.coeff S := rfl
@[simp] lemma smul_coeff (r : R) (a : SqZeroAlg R m) (S : Finset (Fin m)) :
    (r • a).coeff S = r * a.coeff S := rfl
lemma mul_coeff (a b : SqZeroAlg R m) (S : Finset (Fin m)) :
    (a * b).coeff S = ∑ I ∈ S.powerset, a.coeff I * b.coeff (S \ I) := rfl

lemma mul_assoc_aux (a b c : SqZeroAlg R m) : (a * b) * c = a * (b * c) := by
  ext S
  simp only [mul_coeff, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x ∈ S.powerset, ∑ i ∈ x.powerset, a.coeff i * b.coeff (x \ i) * c.coeff (S \ x)
      = ∑ p ∈ S.powerset.sigma (fun x => x.powerset),
          a.coeff p.2 * b.coeff (p.1 \ p.2) * c.coeff (S \ p.1) :=
        Finset.sum_sigma' S.powerset (fun x => x.powerset)
          (fun x i => a.coeff i * b.coeff (x \ i) * c.coeff (S \ x))
    _ = ∑ q ∈ S.powerset.sigma (fun x => (S \ x).powerset),
          a.coeff q.1 * (b.coeff q.2 * c.coeff ((S \ q.1) \ q.2)) := by
        refine Finset.sum_nbij'
          (fun p : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          (fun q : Σ _ : Finset (Fin m), Finset (Fin m) => (⟨q.1 ∪ q.2, q.1⟩ : Σ _ : Finset (Fin m), Finset (Fin m)))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨h.2.trans h.1, Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl I)⟩
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h ⊢
          exact ⟨Finset.union_subset h.1 (h.2.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          exact Sigma.ext (Finset.union_sdiff_of_subset h.2) (heq_of_eq rfl)
        · rintro ⟨I, K⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hdisj : Disjoint I K := Disjoint.mono_right h.2 disjoint_sdiff_self_right
          exact Sigma.ext rfl (heq_of_eq (Finset.union_sdiff_cancel_left hdisj))
        · rintro ⟨J, I⟩ h
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h
          have hsdiff : (S \ I) \ (J \ I) = S \ J := by
            ext x
            simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨⟨hxS, hxI⟩, hnot⟩
              exact ⟨hxS, fun hxJ => hnot ⟨hxJ, hxI⟩⟩
            · rintro ⟨hxS, hxJ⟩
              exact ⟨⟨hxS, fun hxI => hxJ (h.2 hxI)⟩, fun h' => hxJ h'.1⟩
          rw [hsdiff, mul_assoc]
    _ = ∑ x ∈ S.powerset, ∑ i ∈ (S \ x).powerset,
          a.coeff x * (b.coeff i * c.coeff ((S \ x) \ i)) :=
        (Finset.sum_sigma' S.powerset (fun x => (S \ x).powerset)
          (fun x i => a.coeff x * (b.coeff i * c.coeff ((S \ x) \ i)))).symm

lemma mul_comm_aux (a b : SqZeroAlg R m) : a * b = b * a := by
  ext S
  simp only [mul_coeff]
  refine Finset.sum_nbij' (fun I => S \ I) (fun I => S \ I) ?_ ?_ ?_ ?_ ?_
  · intro I _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro I _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro I hI; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI)
  · intro I hI; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI)
  · intro I hI
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI), mul_comm]

lemma one_mul_aux (a : SqZeroAlg R m) : (1 : SqZeroAlg R m) * a = a := by
  ext S
  simp only [mul_coeff, one_coeff]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro I _ hI; simp [hI]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h

instance : CommRing (SqZeroAlg R m) where
  add_assoc a b c := by ext S; exact add_assoc _ _ _
  zero_add a := by ext S; exact zero_add _
  add_zero a := by ext S; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext S; exact neg_add_cancel _
  add_comm a b := by ext S; exact add_comm _ _
  sub_eq_add_neg a b := by ext S; exact sub_eq_add_neg _ _
  left_distrib a b c := by
    ext S; simp only [mul_coeff, add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext S; simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul a := by ext S; simp [mul_coeff]
  mul_zero a := by ext S; simp [mul_coeff]
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one a := by rw [mul_comm_aux, one_mul_aux]
  mul_comm := mul_comm_aux

def algebraMapHom : R →+* SqZeroAlg R m where
  toFun r := r • 1
  map_one' := by ext S; simp
  map_mul' r s := by
    ext S; simp only [smul_coeff, one_coeff, mul_coeff]
    rw [Finset.sum_eq_single ∅]
    · by_cases h : S = ∅ <;> simp [h]
    · intro I _ hI; simp [hI]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h
  map_zero' := by ext S; simp
  map_add' r s := by
    ext S; by_cases h : S = ∅ <;> simp [h]

instance : Algebra R (SqZeroAlg R m) where
  algebraMap := algebraMapHom
  smul := (· • ·)
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by
    ext S
    simp only [smul_coeff, mul_coeff, algebraMapHom, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, one_coeff]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro I _ hI; simp [hI]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset S)) h

@[simp] lemma algebraMap_coeff (r : R) (S : Finset (Fin m)) :
    (algebraMap R (SqZeroAlg R m) r).coeff S = if S = ∅ then r else 0 := by
  change (r • (1 : SqZeroAlg R m)).coeff S = _
  by_cases h : S = ∅ <;> simp [h]

@[simp] lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → SqZeroAlg R m) (S : Finset (Fin m)) :
    (∑ i ∈ s, f i).coeff S = ∑ i ∈ s, (f i).coeff S := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_coeff, ih, Finset.sum_insert ha]

/-- Base change of `SqZeroAlg` along a ring homomorphism `φ : R →+* S`. -/
def map {S : Type*} [CommRing S] (φ : R →+* S) : SqZeroAlg R m →+* SqZeroAlg S m where
  toFun a := ⟨fun I => φ (a.coeff I)⟩
  map_one' := by ext I; by_cases h : I = ∅ <;> simp [h]
  map_mul' a b := by ext I; simp [mul_coeff, map_sum, map_mul]
  map_zero' := by ext I; simp
  map_add' a b := by ext I; simp

@[simp] lemma map_coeff {S : Type*} [CommRing S] (φ : R →+* S)
    (a : SqZeroAlg R m) (I : Finset (Fin m)) :
    (map φ a).coeff I = φ (a.coeff I) := rfl

/-- Basis squarefree monomial `x_I = ∏_{k ∈ I} x_k`. -/
def monom (I : Finset (Fin m)) : SqZeroAlg R m :=
  ⟨fun J => if J = I then 1 else 0⟩

@[simp] lemma monom_coeff (I J : Finset (Fin m)) :
    (monom I : SqZeroAlg R m).coeff J = if J = I then 1 else 0 := rfl

@[simp] lemma monom_empty : (monom ∅ : SqZeroAlg R m) = 1 := by
  ext J; simp

lemma monom_mul_monom (I J : Finset (Fin m)) :
    (monom I : SqZeroAlg R m) * monom J = if Disjoint I J then monom (I ∪ J) else 0 := by
  ext S
  simp only [mul_coeff, monom_coeff]
  by_cases hIJ : Disjoint I J
  · rw [ite_eq_left hIJ, monom_coeff]
    by_cases hS : S = I ∪ J
    · subst hS
      rw [ite_eq_left rfl, Finset.sum_eq_single I]
      · simp [Finset.union_sdiff_cancel_left hIJ]
      · intro K _ hK; simp [hK]
      · intro h; exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) h
    · rw [ite_eq_right hS]
      refine Finset.sum_eq_zero fun K hK => ?_
      by_cases hKI : K = I
      · subst hKI
        have hne : S \ K ≠ J := by
          intro heq
          apply hS
          rw [← heq, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hK)]
        simp [hne]
      · simp [hKI]
  · rw [ite_eq_right hIJ, zero_coeff]
    refine Finset.sum_eq_zero fun K hK => ?_
    by_cases hKI : K = I
    · subst hKI
      have hne : S \ K ≠ J := by
        intro heq
        apply hIJ
        rw [← heq]
        exact disjoint_sdiff_self_right
      simp [hne]
    · simp [hKI]

/-- Coordinate generator `x_k`. -/
def var (k : Fin m) : SqZeroAlg R m := monom {k}

@[simp] lemma var_coeff (k : Fin m) (S : Finset (Fin m)) :
    (var k : SqZeroAlg R m).coeff S = if S = {k} then 1 else 0 := rfl

@[simp] lemma var_mul_self (k : Fin m) : (var k : SqZeroAlg R m) * var k = 0 := by
  simp [var, monom_mul_monom]

@[simp] lemma var_sq (k : Fin m) : (var k : SqZeroAlg R m) ^ 2 = 0 := by
  rw [sq, var_mul_self]

lemma prod_var (I : Finset (Fin m)) : ∏ k ∈ I, (var k : SqZeroAlg R m) = monom I := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, var, monom_mul_monom]
      have hdisj : Disjoint ({a} : Finset (Fin m)) s := Finset.disjoint_singleton_left.mpr ha
      rw [ite_eq_left hdisj, Finset.singleton_union]

/-- Linear form `∑ k, v k • x_k` in `SqZeroAlg R m`. -/
def linForm (v : Fin m → R) : SqZeroAlg R m :=
  ∑ k : Fin m, v k • var k

lemma linForm_coeff (v : Fin m → R) (S : Finset (Fin m)) :
    (linForm v).coeff S = ∑ k : Fin m, if S = {k} then v k else 0 := by
  simp [linForm]

@[simp] lemma linForm_coeff_singleton (v : Fin m → R) (k : Fin m) :
    (linForm v).coeff {k} = v k := by
  rw [linForm_coeff, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma linForm_coeff_of_card_ne_one (v : Fin m → R) {S : Finset (Fin m)} (hS : S.card ≠ 1) :
    (linForm v).coeff S = 0 := by
  rw [linForm_coeff]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : S ≠ {k} := fun h => hS (by rw [h, Finset.card_singleton])
  simp [hne]

lemma map_linForm {S : Type*} [CommRing S] (φ : R →+* S) (v : Fin m → R) :
    map φ (linForm v) = linForm (fun k => φ (v k)) := by
  ext I
  simp only [map_coeff, linForm_coeff, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma linForm_add (u v : Fin m → R) : linForm (u + v) = linForm u + linForm v := by
  ext I
  simp only [linForm_coeff, add_coeff, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma linForm_smul (r : R) (v : Fin m → R) : linForm (r • v) = r • linForm v := by
  ext I
  simp only [linForm_coeff, smul_coeff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

lemma linForm_sum {ι : Type*} (s : Finset ι) (f : ι → Fin m → R) :
    linForm (∑ i ∈ s, f i) = ∑ i ∈ s, linForm (f i) := by
  induction s using Finset.induction_on with
  | empty => ext I; simp [linForm_coeff]
  | insert a s ha ih => rw [Finset.sum_insert ha, linForm_add, ih, Finset.sum_insert ha]

/-- Homogeneity of degree `e` in `SqZeroAlg R m`. -/
def IsHomog (e : ℕ) (a : SqZeroAlg R m) : Prop :=
  ∀ S : Finset (Fin m), S.card ≠ e → a.coeff S = 0

lemma IsHomog.zero (e : ℕ) : IsHomog e (0 : SqZeroAlg R m) := fun _ _ => rfl
lemma IsHomog.one : IsHomog 0 (1 : SqZeroAlg R m) := fun S hS => by
  simp [Finset.card_eq_zero.not.mp hS]
lemma IsHomog.add {e} {a b : SqZeroAlg R m} (ha : IsHomog e a) (hb : IsHomog e b) :
    IsHomog e (a + b) := fun S hS => by simp [ha S hS, hb S hS]
lemma IsHomog.neg {e} {a : SqZeroAlg R m} (ha : IsHomog e a) :
    IsHomog e (-a) := fun S hS => by simp [ha S hS]
lemma IsHomog.smul {e} (r : R) {a : SqZeroAlg R m} (ha : IsHomog e a) :
    IsHomog e (r • a) := fun S hS => by simp [ha S hS]
lemma IsHomog.linForm (v : Fin m → R) : IsHomog 1 (linForm v) :=
  fun _ hS => linForm_coeff_of_card_ne_one v hS

lemma IsHomog.mul {e₁ e₂} {a b : SqZeroAlg R m} (ha : IsHomog e₁ a) (hb : IsHomog e₂ b) :
    IsHomog (e₁ + e₂) (a * b) := by
  intro S hS
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun I hI => ?_
  have hsub := Finset.mem_powerset.mp hI
  by_cases h1 : I.card = e₁
  · have h2 : (S \ I).card ≠ e₂ := by
      have hcard := Finset.card_sdiff_add_card_eq_card hsub
      omega
    rw [hb _ h2, mul_zero]
  · rw [ha _ h1, zero_mul]

lemma IsHomog.pow {e} {a : SqZeroAlg R m} (ha : IsHomog e a) :
    ∀ k : ℕ, IsHomog (k * e) (a ^ k)
  | 0 => by simpa using IsHomog.one
  | k + 1 => by
      rw [pow_succ, Nat.add_mul, one_mul]
      exact (ha.pow k).mul ha

/-- Exact coefficient formula for the `k`-th power of a linear form in `SqZeroAlg R m`. -/
lemma linForm_pow_coeff (v : Fin m → R) :
    ∀ (k : ℕ) (S : Finset (Fin m)),
      ((linForm v) ^ k).coeff S = if S.card = k then (k.factorial : R) * ∏ a ∈ S, v a else 0
  | 0, S => by
      simp only [pow_zero, one_coeff, Nat.factorial_zero, Nat.cast_one, one_mul]
      by_cases h : S = ∅
      · subst h; simp
      · have hne : S.card ≠ 0 := Finset.card_eq_zero.not.mpr h
        simp [h, hne]
  | k + 1, S => by
      rw [pow_succ, mul_coeff]
      by_cases hS : S.card = k + 1
      · rw [ite_eq_left hS]
        have hsub : S.image (fun a => S.erase a) ⊆ S.powerset := by
          intro I hI
          rcases Finset.mem_image.mp hI with ⟨a, _, rfl⟩
          exact Finset.mem_powerset.mpr (Finset.erase_subset a S)
        have hsum_eq :
            ∑ I ∈ S.powerset, ((linForm v) ^ k).coeff I * (linForm v).coeff (S \ I) =
            ∑ I ∈ S.image (fun a => S.erase a),
              ((linForm v) ^ k).coeff I * (linForm v).coeff (S \ I) := by
          symm
          refine Finset.sum_subset hsub fun I hI hnot => ?_
          by_cases h1 : (S \ I).card = 1
          · exfalso
            obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
            have haS : a ∈ S := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
            have hIeq : I = S.erase a := by
              ext b
              simp only [Finset.mem_erase]
              constructor
              · intro hb
                refine ⟨fun hba => ?_, Finset.mem_powerset.mp hI hb⟩
                subst hba
                exact (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self b)).2 hb
              · rintro ⟨hba, hbS⟩
                by_contra hbI
                have hmem : b ∈ S \ I := Finset.mem_sdiff.mpr ⟨hbS, hbI⟩
                rw [ha_eq, Finset.mem_singleton] at hmem
                exact hba hmem
            exact hnot (Finset.mem_image.mpr ⟨a, haS, hIeq.symm⟩)
          · rw [linForm_coeff_of_card_ne_one v h1, mul_zero]
        rw [hsum_eq, Finset.sum_image]
        · have hterm : ∀ a ∈ S,
              ((linForm v) ^ k).coeff (S.erase a) * (linForm v).coeff (S \ S.erase a) =
              (k.factorial : R) * ∏ b ∈ S, v b := by
            intro a ha
            have hsdiff : S \ S.erase a = {a} := by
              ext b
              simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
              constructor
              · rintro ⟨hbS, hnot⟩
                by_contra hne
                exact hnot ⟨hne, hbS⟩
              · rintro rfl
                exact ⟨ha, fun h => h.1 rfl⟩
            have hcard : (S.erase a).card = k := by
              rw [Finset.card_erase_of_mem ha, hS]; omega
            rw [hsdiff, linForm_pow_coeff v k (S.erase a), ite_eq_left hcard, linForm_coeff_singleton,
                mul_assoc, ← Finset.prod_erase_mul S v ha]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS, nsmul_eq_mul,
              Nat.factorial_succ, Nat.cast_mul, mul_assoc]
        · intro a ha b hb heq
          dsimp only at heq
          by_contra hne
          have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, hb⟩
          rw [heq] at hb_in
          exact (Finset.mem_erase.mp hb_in).1 rfl
      · rw [ite_eq_right hS]
        refine Finset.sum_eq_zero fun I hI => ?_
        rw [linForm_pow_coeff v k I]
        by_cases hIcard : I.card = k
        · rw [ite_eq_left hIcard]
          have hne1 : (S \ I).card ≠ 1 := by
            have hc := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hI)
            omega
          rw [linForm_coeff_of_card_ne_one v hne1, mul_zero]
        · rw [ite_eq_right hIcard, zero_mul]

/-- In characteristic `p`, every linear form satisfies `u^p = 0` in `SqZeroAlg R m`. -/
lemma linForm_pow_char_eq_zero {p : ℕ} [CharP R p] (hp : p.Prime) (v : Fin m → R) :
    (linForm v) ^ p = 0 := by
  ext S
  rw [linForm_pow_coeff, zero_coeff]
  split_ifs with hS
  · have hdvd : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.cast_mul, CharP.cast_eq_zero R p, zero_mul, zero_mul]
  · rfl

/-- In characteristic `p`, any homogeneous linear combination has `p`-th power zero. -/
lemma homog_one_pow_char_eq_zero {p : ℕ} [CharP R p] (hp : p.Prime)
    {u : SqZeroAlg R m} (hu : IsHomog 1 u) : u ^ p = 0 := by
  have heq : u = linForm (fun k => u.coeff {k}) := by
    ext S
    by_cases hS : S.card = 1
    · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hS
      simp
    · rw [hu S hS, linForm_coeff_of_card_ne_one _ hS]
  rw [heq]
  exact linForm_pow_char_eq_zero hp _

/-- Canonical algebra homomorphism `R[x_1, ..., x_m] → A_m(R)`. -/
def toSqZero : MvPolynomial (Fin m) R →ₐ[R] SqZeroAlg R m :=
  MvPolynomial.aeval (var : Fin m → SqZeroAlg R m)

@[simp] lemma toSqZero_X (k : Fin m) : toSqZero (MvPolynomial.X k : MvPolynomial (Fin m) R) = var k := by
  simp [toSqZero]

/-- Indicator exponent vector `∑_{a ∈ S} e_a : Fin m →₀ ℕ`. -/
def sqfreeDeg (S : Finset (Fin m)) : Fin m →₀ ℕ :=
  ∑ a ∈ S, Finsupp.single a 1

lemma sqfreeDeg_apply (S : Finset (Fin m)) (k : Fin m) :
    sqfreeDeg S k = if k ∈ S then 1 else 0 := by
  unfold sqfreeDeg
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply, ih]
      by_cases hk : k = a
      · subst hk; simp [ha]
      · have hne : a ≠ k := Ne.symm hk
        simp [hk, hne]

lemma toSqZero_monomial (d : Fin m →₀ ℕ) (r : R) :
    toSqZero (MvPolynomial.monomial d r) =
      if ∀ k, d k ≤ 1 then r • monom d.support else 0 := by
  rw [toSqZero, MvPolynomial.aeval_monomial]
  split_ifs with hd
  · rw [← prod_var, Algebra.smul_def]
    congr 1
    rw [Finsupp.prod]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hpos : 0 < d k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    have h1 : d k = 1 := by have := hd k; omega
    rw [h1, pow_one]
  · push Not at hd
    obtain ⟨k, hk⟩ := hd
    have hk_supp : k ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
    rw [Finsupp.prod, ← Finset.mul_prod_erase d.support _ hk_supp]
    have hpow0 : (var k : SqZeroAlg R m) ^ d k = 0 := by
      have : d k = (d k - 2) + 2 := by omega
      rw [this, pow_add, var_sq, mul_zero]
    rw [hpow0, zero_mul, mul_zero]

/-- Universal squarefree coefficient bridge: for EVERY polynomial `P ∈ R[x_1,...,x_m]`
    and every squarefree monomial `S`, `(toSqZero P).coeff S` equals the coefficient of
    `∏_{a ∈ S} X_a` in `P`. -/
lemma toSqZero_coeff_squarefree (P : MvPolynomial (Fin m) R) (S : Finset (Fin m)) :
    (toSqZero P).coeff S = P.coeff (sqfreeDeg S) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d r =>
      rw [toSqZero_monomial, MvPolynomial.coeff_monomial]
      by_cases h : d = sqfreeDeg S
      · subst h
        have hle : ∀ k, sqfreeDeg S k ≤ 1 := fun k => by rw [sqfreeDeg_apply]; split_ifs <;> omega
        have hsupp : (sqfreeDeg S).support = S := by
          ext k; simp [Finsupp.mem_support_iff, sqfreeDeg_apply]
        rw [ite_eq_left hle, ite_eq_left rfl, smul_coeff, hsupp, monom_coeff, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right h]
        split_ifs with hle
        · rw [smul_coeff, monom_coeff]
          have hne : S ≠ d.support := by
            intro heq
            apply h
            ext k
            rw [sqfreeDeg_apply, heq]
            have := hle k
            by_cases hk : d k = 0
            · have hnot : k ∉ d.support := by simp [Finsupp.mem_support_iff, hk]
              simp [hnot, hk]
            · have hmem : k ∈ d.support := Finsupp.mem_support_iff.mpr hk
              rw [ite_eq_left hmem]; omega
          rw [ite_eq_right hne, mul_zero]
        · rfl
  | add P Q ihP ihQ =>
      rw [map_add, add_coeff, ihP, ihQ]
      exact (congrArg (fun f => f (sqfreeDeg S)) (AddMonoidAlgebra.coeff_add P Q)).symm

lemma toSqZero_linForm (v : Fin m → R) :
    toSqZero (∑ k : Fin m, MvPolynomial.C (v k) * MvPolynomial.X k) = linForm v := by
  simp only [map_sum, map_mul, toSqZero_X, linForm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toSqZero, MvPolynomial.aeval_C, ← Algebra.smul_def]

end CommRing

end SqZeroAlg

/-! ### Support of linear forms, `B(U)`, and invariance under field extensions -/

section Support

variable {K : Type*} [Field K] {m : ℕ}

/-- Coordinate support of a vector `v : Fin m → K`. -/
def vecSupp (v : Fin m → K) : Finset (Fin m) :=
  Finset.univ.filter fun a => v a ≠ 0

/-- Joint coordinate support of a subspace `W ≤ (Fin m → K)`. -/
def subspaceSupp (W : Submodule K (Fin m → K)) : Finset (Fin m) :=
  Finset.univ.filter fun a => ∃ w ∈ W, w a ≠ 0

/-- Subspace of `U` consisting of vectors supported on `S`. -/
def supportedOn (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) : Submodule K (Fin m → K) where
  carrier := {w ∈ U | ∀ a, a ∉ S → w a = 0}
  add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
    ⟨U.add_mem ha hb, fun i hi => by simp [ha' i hi, hb' i hi]⟩
  zero_mem' := ⟨U.zero_mem, fun _ _ => rfl⟩
  smul_mem' := fun r _ ⟨ha, ha'⟩ =>
    ⟨U.smul_mem r ha, fun i hi => by simp [ha' i hi]⟩

lemma supportedOn_le (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) :
    supportedOn U S ≤ U := fun _ hw => hw.1

lemma subspaceSupp_supportedOn_subset (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) :
    subspaceSupp (supportedOn U S) ⊆ S := by
  intro a ha
  obtain ⟨w, hw, hwa⟩ := (Finset.mem_filter.mp ha).2
  by_contra hnot
  exact hwa (hw.2 a hnot)

lemma le_supportedOn_subspaceSupp {U W : Submodule K (Fin m → K)} (hWU : W ≤ U) :
    W ≤ supportedOn U (subspaceSupp W) := by
  intro w hw
  refine ⟨hWU hw, fun a ha => ?_⟩
  by_contra hne
  exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, w, hw, hne⟩)

/-- The support-deficiency invariant
    `B(U) = min_{W ≤ U} (|supp W| + 2(p - 1)(dim U - dim W))`,
    computed directly over the finite set of coordinate subsets `S ⊆ Fin m`. -/
def BU (p : ℕ) (U : Submodule K (Fin m → K)) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun S : Finset (Fin m) =>
    S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (supportedOn U S))

lemma BU_le_set (p : ℕ) (U : Submodule K (Fin m → K)) (S : Finset (Fin m)) :
    BU p U ≤ S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (supportedOn U S)) :=
  Finset.inf'_le _ (Finset.mem_univ S)

lemma BU_le_subspace (p : ℕ) {U W : Submodule K (Fin m → K)} (hWU : W ≤ U) :
    BU p U ≤ (subspaceSupp W).card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) := by
  have hle : Module.finrank K W ≤ Module.finrank K (supportedOn U (subspaceSupp W)) :=
    Submodule.finrank_mono (le_supportedOn_subspaceSupp hWU)
  have h1 := BU_le_set p U (subspaceSupp W)
  have h2 : Module.finrank K U - Module.finrank K (supportedOn U (subspaceSupp W))
      ≤ Module.finrank K U - Module.finrank K W := Nat.sub_le_sub_left hle _
  have h3 := Nat.mul_le_mul_left (2 * (p - 1)) h2
  omega

lemma exists_subspace_BU_eq (p : ℕ) (U : Submodule K (Fin m → K)) :
    ∃ W ≤ U, (subspaceSupp W).card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) = BU p U := by
  obtain ⟨S, _, hS⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun S : Finset (Fin m) =>
      S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (supportedOn U S)))
  refine ⟨supportedOn U S, supportedOn_le U S, le_antisymm ?_ (BU_le_subspace p (supportedOn_le U S))⟩
  have hcard : (subspaceSupp (supportedOn U S)).card ≤ S.card :=
    Finset.card_le_card (subspaceSupp_supportedOn_subset U S)
  have hBUeq : BU p U = S.card + 2 * (p - 1) * (Module.finrank K U - Module.finrank K (supportedOn U S)) := hS
  rw [hBUeq]
  omega

lemma BU_le_top (p : ℕ) (U : Submodule K (Fin m → K)) :
    BU p U ≤ 2 * (p - 1) * Module.finrank K U := by
  have h := BU_le_subspace p (bot_le : (⊥ : Submodule K (Fin m → K)) ≤ U)
  have hsupp : subspaceSupp (⊥ : Submodule K (Fin m → K)) = ∅ := by
    ext a; simp [subspaceSupp]
  rw [hsupp, Finset.card_empty, finrank_bot, Nat.sub_zero, zero_add] at h
  exact h

/-- Equivalence of `B(U) > 2(p - 1) n - p` with support condition (1) of Theorem 2. -/
lemma BU_gt_iff {p : ℕ} (hp : 2 ≤ p) (U : Submodule K (Fin m → K)) :
    2 * (p - 1) * Module.finrank K U < BU p U + p ↔
    ∀ W ≤ U, W ≠ ⊥ → (2 * Module.finrank K W - 1) * (p - 1) ≤ (subspaceSupp W).card := by
  constructor
  · intro hBU W hWU hWne
    have h1 := BU_le_subspace p hWU
    have hw_pos : 1 ≤ Module.finrank K W := by
      have hne0 : Module.finrank K W ≠ 0 := fun hz => hWne (Submodule.finrank_eq_zero.mp hz)
      omega
    have hw_le : Module.finrank K W ≤ Module.finrank K U := Submodule.finrank_mono hWU
    have hmul : 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) +
        2 * (p - 1) * Module.finrank K W = 2 * (p - 1) * Module.finrank K U := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hw_le]
    have hmul2 : (2 * Module.finrank K W - 1) * (p - 1) + (p - 1)
        = 2 * (p - 1) * Module.finrank K W := by
      zify [hw_pos, show 1 ≤ p by omega, show 1 ≤ 2 * Module.finrank K W by omega]
      ring
    omega
  · intro hcond
    obtain ⟨W, hWU, hWeq⟩ := exists_subspace_BU_eq p U
    rw [← hWeq]
    by_cases hW : W = ⊥
    · subst hW
      have hsupp : subspaceSupp (⊥ : Submodule K (Fin m → K)) = ∅ := by
        ext a; simp [subspaceSupp]
      rw [hsupp, Finset.card_empty, finrank_bot, Nat.sub_zero, zero_add]
      omega
    · have hc := hcond W hWU hW
      have hw_pos : 1 ≤ Module.finrank K W := by
        have hne0 : Module.finrank K W ≠ 0 := fun hz => hW (Submodule.finrank_eq_zero.mp hz)
        omega
      have hw_le : Module.finrank K W ≤ Module.finrank K U := Submodule.finrank_mono hWU
      have hmul : 2 * (p - 1) * (Module.finrank K U - Module.finrank K W) +
          2 * (p - 1) * Module.finrank K W = 2 * (p - 1) * Module.finrank K U := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hw_le]
      have hmul2 : (2 * Module.finrank K W - 1) * (p - 1) + (p - 1)
          = 2 * (p - 1) * Module.finrank K W := by
        zify [hw_pos, show 1 ≤ p by omega, show 1 ≤ 2 * Module.finrank K W by omega]
        ring
      omega

/-- Padding a rectangular matrix with zeros into a square `(r + c) × (r + c)` block matrix
    (placing `M` in the top-right `r × c` block) preserves its rank. -/
lemma rank_fromBlocks_zero {F : Type*} [Field F] {r c : ℕ}
    (M : Matrix (Fin r) (Fin c) F) :
    (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) F) M
      (0 : Matrix (Fin c) (Fin r) F) (0 : Matrix (Fin c) (Fin c) F)).rank = M.rank := by
  let A : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) F :=
    Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) F) M
      (0 : Matrix (Fin c) (Fin r) F) (0 : Matrix (Fin c) (Fin c) F)
  let emb : (Fin r → F) →ₗ[F] (Fin r ⊕ Fin c → F) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin c) F F).symm.toLinearMap ∘ₗ
      LinearMap.inl F (Fin r → F) (Fin c → F)
  have hemb_apply : ∀ (v : Fin r → F) (i : Fin r ⊕ Fin c),
      emb v i = Sum.elim v 0 i := by
    intro v i; cases i <;> rfl
  have hrange : LinearMap.range A.mulVecLin = Submodule.map emb (LinearMap.range M.mulVecLin) := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨M.mulVec (x ∘ Sum.inr), ⟨x ∘ Sum.inr, rfl⟩, ?_⟩
      ext i
      rw [hemb_apply]
      cases i with
      | inl a => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
      | inr b => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      refine ⟨Sum.elim 0 z, ?_⟩
      ext i
      rw [hemb_apply]
      cases i with
      | inl a => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
      | inr b => simp [A, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
  have hinj : Function.Injective emb := by
    intro a b hab
    ext i
    have h := congrFun hab (Sum.inl i)
    simpa [hemb_apply] using h
  change Module.finrank F (LinearMap.range A.mulVecLin) =
    Module.finrank F (LinearMap.range M.mulVecLin)
  rw [hrange]
  have hdom : LinearMap.range (emb.domRestrict (LinearMap.range M.mulVecLin)) =
      Submodule.map emb (LinearMap.range M.mulVecLin) := by
    ext v; simp [Submodule.mem_map]
  rw [← hdom]
  exact (LinearEquiv.ofInjective (emb.domRestrict (LinearMap.range M.mulVecLin))
    (fun a b h => Subtype.ext (hinj h))).finrank_eq.symm

/-- Square matrix rank is invariant under any ring homomorphism between fields. -/
lemma matrix_rank_map_eq_sq {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K₁) :
    (A.map φ).rank = A.rank := by
  obtain ⟨V, U, e, hV, hU, hform⟩ := Matrix.exists_rank_normal_form A
  have hVdet : IsUnit (V.map φ).det := by
    have h : (V.map φ).det = φ V.det := by simpa using (φ.map_det V).symm
    rw [h]
    exact ((Matrix.isUnit_iff_isUnit_det V).mp hV).map φ
  have hUdet : IsUnit (U.map φ).det := by
    have h : (U.map φ).det = φ U.det := by simpa using (φ.map_det U).symm
    rw [h]
    exact ((Matrix.isUnit_iff_isUnit_det U).mp hU).map φ
  have hmap_form : (V.map φ) * (A.map φ) * (U.map φ) =
      (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K₂) 0 0 0).submatrix e e := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hform]
    ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    cases e i <;> cases e j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hr1 : (A.map φ).rank = ((V.map φ) * (A.map φ) * (U.map φ)).rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det (U.map φ) ((V.map φ) * (A.map φ)) hUdet,
        Matrix.rank_mul_eq_right_of_isUnit_det (V.map φ) (A.map φ) hVdet]
  rw [hr1, hmap_form, Matrix.rank_submatrix _ e e]
  have hdiag : (Matrix.fromBlocks (1 : Matrix (Fin A.rank) (Fin A.rank) K₂)
      (0 : Matrix (Fin A.rank) (Fin (Fintype.card ι - A.rank)) K₂) 0 0) =
      Matrix.diagonal (Sum.elim (fun _ => (1 : K₂)) (fun _ => 0)) := by
    ext i j; cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.diagonal, Matrix.one_apply]
  rw [hdiag, Matrix.rank_diagonal]
  have heq : Fintype.card {i : Fin A.rank ⊕ Fin (Fintype.card ι - A.rank) //
      Sum.elim (fun _ => (1 : K₂)) (fun _ => 0) i ≠ 0} = Fintype.card (Fin A.rank) := by
    refine Fintype.card_congr
      { toFun := fun x => match x with
          | ⟨Sum.inl a, _⟩ => a
          | ⟨Sum.inr _, h⟩ => absurd rfl h
        invFun := fun a => ⟨Sum.inl a, one_ne_zero⟩
        left_inv := fun x => match x with
          | ⟨Sum.inl _, _⟩ => rfl
          | ⟨Sum.inr _, h⟩ => absurd rfl h
        right_inv := fun _ => rfl }
  simpa using heq

/-- Matrix rank is invariant under any ring homomorphism between fields (in particular field extensions
    and the Frobenius map in char `p`). -/
lemma matrix_rank_map_eq {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    {r c : ℕ} (M : Matrix (Fin r) (Fin c) K₁) :
    (M.map φ).rank = M.rank := by
  let A : Matrix (Fin r ⊕ Fin c) (Fin r ⊕ Fin c) K₁ :=
    Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K₁) M
      (0 : Matrix (Fin c) (Fin r) K₁) (0 : Matrix (Fin c) (Fin c) K₁)
  have hAmap : A.map φ = Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K₂) (M.map φ)
      (0 : Matrix (Fin c) (Fin r) K₂) (0 : Matrix (Fin c) (Fin c) K₂) := by
    ext i j; cases i <;> cases j <;> simp [A, Matrix.fromBlocks]
  rw [← rank_fromBlocks_zero (M.map φ), ← hAmap, matrix_rank_map_eq_sq φ A, rank_fromBlocks_zero]

/-- Row space of a matrix `M`. -/
def rowSpace {F : Type*} [Field F] {n m : ℕ} (M : Matrix (Fin n) (Fin m) F) :
    Submodule F (Fin m → F) :=
  Submodule.span F (Set.range fun i : Fin n => fun a : Fin m => M i a)

lemma finrank_rowSpace {F : Type*} [Field F] {n m : ℕ} (M : Matrix (Fin n) (Fin m) F) :
    Module.finrank F (rowSpace M) = M.rank := by
  rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
  rfl

/-- Nullity formula for `supportedOn (rowSpace M) S` when rows of `M` are linearly independent:
    `dim {u ∈ rowSpace M | supp u ⊆ S} + rank (M restricted to Sᶜ) = n`. -/
lemma finrank_supportedOn_rowSpace {F : Type*} [Field F] {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) F) (hli : LinearIndependent F (fun i : Fin n => fun a : Fin m => M i a))
    (S : Finset (Fin m)) :
    Module.finrank F (supportedOn (rowSpace M) S) +
      (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then 0 else M i a).rank = n := by
  let f : (Fin n → F) →ₗ[F] (Fin m → F) := Mᵀ.mulVecLin
  have hf_apply : ∀ c a, f c a = ∑ i : Fin n, M i a * c i := by
    intro c a; simp [f, Matrix.vecMul, dotProduct, mul_comm]
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum : ∑ i : Fin n, c i • (fun a => M i a) = 0 := by
      ext a
      have ha := congrFun hc a
      rw [hf_apply] at ha
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using ha
    exact funext (Fintype.linearIndependent_iff.mp hli c hsum)
  let M' : Matrix (Fin n) (Fin m) F := Matrix.of fun i a => if a ∈ S then 0 else M i a
  let g : (Fin n → F) →ₗ[F] (Fin m → F) := M'ᵀ.mulVecLin
  have hg_apply : ∀ c a, g c a = if a ∈ S then 0 else f c a := by
    intro c a
    simp only [g, M', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, hf_apply]
    split_ifs <;> simp
  have hmap_ker : Submodule.map f (LinearMap.ker g) = supportedOn (rowSpace M) S := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨?_, fun a ha => ?_⟩
      · have hlin : f c = ∑ i : Fin n, c i • (fun a => M i a) := by
          ext a; rw [hf_apply]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hlin]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · have ha' := congrFun hc a
        rw [hg_apply, ite_eq_right ha] at ha'
        exact ha'
    · rintro ⟨hvU, hvS⟩
      rw [rowSpace, Submodule.mem_span_range_iff_exists_fun] at hvU
      obtain ⟨c, rfl⟩ := hvU
      refine ⟨c, ?_, ?_⟩
      · ext a
        rw [hg_apply]
        split_ifs with ha
        · rfl
        · have h1 := hvS a ha
          rw [hf_apply]
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h1
      · ext a; rw [hf_apply]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hfin1 : Module.finrank F (supportedOn (rowSpace M) S) = Module.finrank F (LinearMap.ker g) := by
    rw [← hmap_ker]
    have hdom : LinearMap.range (f.domRestrict (LinearMap.ker g)) =
        Submodule.map f (LinearMap.ker g) := by
      ext v; simp [Submodule.mem_map]
    rw [← hdom]
    exact (LinearEquiv.ofInjective (f.domRestrict (LinearMap.ker g))
      (fun a b h => Subtype.ext (hf_inj h))).finrank_eq.symm
  have hfin2 : Module.finrank F (LinearMap.range g) = M'.rank := by
    rw [← Matrix.rank_transpose]; rfl
  have hnull := LinearMap.finrank_range_add_finrank_ker g
  rw [Module.finrank_fin_fun] at hnull
  rw [hfin1, ← hfin2]
  omega

/-- Linear independence of rows is preserved by any field hom `φ : K₁ →+* K₂`. -/
lemma linearIndependent_rows_map {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    {n m : ℕ} (M : Matrix (Fin n) (Fin m) K₁)
    (hli : LinearIndependent K₁ (fun i : Fin n => fun a : Fin m => M i a)) :
    LinearIndependent K₂ (fun i : Fin n => fun a : Fin m => (M.map φ) i a) := by
  have hrank : M.rank = n := by
    rw [← finrank_rowSpace, rowSpace, finrank_span_eq_card hli, Fintype.card_fin]
  have hrank₂ : (M.map φ).rank = n := by rw [matrix_rank_map_eq, hrank]
  let f : (Fin n → K₂) →ₗ[K₂] (Fin m → K₂) := (M.map φ)ᵀ.mulVecLin
  have hrange : Module.finrank K₂ (LinearMap.range f) = n := by
    change ((M.map φ)ᵀ).rank = n
    rw [Matrix.rank_transpose, hrank₂]
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, Module.finrank_fin_fun] at hnull
  have hker0 : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hfc : f c = 0 := by
    ext a
    have ha := congrFun hc a
    simpa [f, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha
  have hmem : c ∈ LinearMap.ker f := hfc
  rw [hker0, Submodule.mem_bot] at hmem
  exact fun i => congrFun hmem i

/-- Field-extension invariance of `B(U)`: for a matrix `M` with linearly independent rows over `K₁`
    and any field hom `φ : K₁ →+* K₂`, `B(rowSpace (M.map φ)) = B(rowSpace M)`. -/
lemma BU_rowSpace_map_eq {K₁ K₂ : Type*} [Field K₁] [Field K₂] (φ : K₁ →+* K₂)
    (p : ℕ) {n m : ℕ} (M : Matrix (Fin n) (Fin m) K₁)
    (hli : LinearIndependent K₁ (fun i : Fin n => fun a : Fin m => M i a)) :
    BU p (rowSpace (M.map φ)) = BU p (rowSpace M) := by
  have hli₂ := linearIndependent_rows_map φ M hli
  have hrank : M.rank = n := by
    rw [← finrank_rowSpace, rowSpace, finrank_span_eq_card hli, Fintype.card_fin]
  have hrank₂ : (M.map φ).rank = n := by rw [matrix_rank_map_eq, hrank]
  unfold BU
  congr 1
  ext S
  have h1 := finrank_supportedOn_rowSpace M hli S
  have h2 := finrank_supportedOn_rowSpace (M.map φ) hli₂ S
  have hM'eq : (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : K₂) else (M.map φ) i a) =
      (Matrix.of fun (i : Fin n) (a : Fin m) => if a ∈ S then (0 : K₁) else M i a).map φ := by
    ext i a; simp only [Matrix.of_apply, Matrix.map_apply]; split_ifs <;> simp
  rw [hM'eq, matrix_rank_map_eq] at h2
  have heq : Module.finrank K₂ (supportedOn (rowSpace (M.map φ)) S) =
      Module.finrank K₁ (supportedOn (rowSpace M) S) := by omega
  rw [finrank_rowSpace, finrank_rowSpace, hrank, hrank₂, heq]

end Support

end AdditiveBases
