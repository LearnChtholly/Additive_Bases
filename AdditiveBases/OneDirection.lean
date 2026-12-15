/-
  AdditiveBases/OneDirection.lean
  Lemma 5 of "Additive bases over prime fields via a weighted Koszul complex":
  If `L` involves all `s` variables of `A_s(K)` with nonzero coefficients (char `K = p > 2`),
  then on `A_s(K) ⊗ ⋀ K e_1` the differential `D_L = L ε_1 + L^{p-1} ι_1` has vanishing
  cohomology in all weights `h < s`.
-/
import AdditiveBases.Exterior

noncomputable section

open scoped BigOperators Classical

namespace AdditiveBases

/-! ### General conjugation invariance of cohomology vanishing -/

/-- Weight-preserving conjugation of differentials preserves cohomology vanishing. -/
lemma cohomVanishes_of_conj {R : Type*} [CommRing R] {m n m' n' : ℕ} {p : ℕ}
    {D₁ : ExtMod R m n →ₗ[R] ExtMod R m n}
    {D₂ : ExtMod R m' n' →ₗ[R] ExtMod R m' n'}
    (e : ExtMod R m n ≃ₗ[R] ExtMod R m' n')
    (he_wt : ∀ h x, ExtMod.IsWeight p h x → ExtMod.IsWeight p h (e x))
    (he_inv_wt : ∀ h y, ExtMod.IsWeight p h y → ExtMod.IsWeight p h (e.symm y))
    (hconj : ∀ x, e (D₁ x) = D₂ (e x))
    {h : ℤ} (hvan : CohomVanishes p D₂ h) :
    CohomVanishes p D₁ h := by
  intro x ⟨hx_wt, hx_cyc⟩
  have hex_cyc : IsCycle p D₂ h (e x) := by
    refine ⟨he_wt h x hx_wt, ?_⟩
    rw [← hconj x, hx_cyc, map_zero]
  obtain ⟨y, hy_wt, hy_eq⟩ := hvan (e x) hex_cyc
  refine ⟨e.symm y, he_inv_wt (h - (p : ℤ)) y hy_wt, ?_⟩
  apply e.injective
  rw [hconj (e.symm y), e.apply_symm_apply, hy_eq]

/-! ### Variable-rescaling isomorphism on `SqZeroAlg` and `ExtMod` -/

section Rescale

variable {K : Type*} [Field K] {s n : ℕ}

/-- Coordinatewise rescaling on `SqZeroAlg K s`: multiplies basis monomial `T` by `∏ a ∈ T, w a`. -/
def scaleAlg (w : Fin s → K) (a : SqZeroAlg K s) : SqZeroAlg K s :=
  ⟨fun T => (∏ i ∈ T, w i) * a.coeff T⟩

@[simp] lemma scaleAlg_coeff (w : Fin s → K) (a : SqZeroAlg K s) (T : Finset (Fin s)) :
    (scaleAlg w a).coeff T = (∏ i ∈ T, w i) * a.coeff T := rfl

lemma scaleAlg_one (w : Fin s → K) : scaleAlg w (1 : SqZeroAlg K s) = 1 := by
  ext T
  simp only [scaleAlg_coeff, SqZeroAlg.one_coeff]
  split_ifs with hT
  · subst hT; simp
  · simp

lemma scaleAlg_mul (w : Fin s → K) (a b : SqZeroAlg K s) :
    scaleAlg w (a * b) = scaleAlg w a * scaleAlg w b := by
  ext T
  simp only [scaleAlg_coeff, SqZeroAlg.mul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hprod : ∏ i ∈ T, w i = (∏ i ∈ T \ J, w i) * ∏ i ∈ J, w i :=
    (Finset.prod_sdiff (Finset.mem_powerset.mp hJ)).symm
  rw [hprod]
  ring

lemma scaleAlg_pow (w : Fin s → K) (a : SqZeroAlg K s) :
    ∀ k : ℕ, scaleAlg w (a ^ k) = (scaleAlg w a) ^ k
  | 0 => by simp [scaleAlg_one]
  | k + 1 => by rw [pow_succ, pow_succ, scaleAlg_mul, scaleAlg_pow w a k]

lemma scaleAlg_linForm (w u : Fin s → K) :
    scaleAlg w (SqZeroAlg.linForm u) = SqZeroAlg.linForm (fun k => w k * u k) := by
  ext T
  by_cases hT : T.card = 1
  · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hT
    simp
  · rw [scaleAlg_coeff, SqZeroAlg.linForm_coeff_of_card_ne_one u hT,
        SqZeroAlg.linForm_coeff_of_card_ne_one _ hT, mul_zero]

/-- Coordinatewise rescaling on `ExtMod K s n`. -/
def scaleExt (w : Fin s → K) : ExtMod K s n →ₗ[K] ExtMod K s n where
  toFun x q := (∏ i ∈ q.1, w i) * x q
  map_add' x y := by ext ⟨T, I⟩; simp [mul_add]
  map_smul' r x := by ext ⟨T, I⟩; simp [mul_left_comm]

@[simp] lemma scaleExt_apply (w : Fin s → K) (x : ExtMod K s n)
    (T : Finset (Fin s)) (I : Finset (Fin n)) :
    scaleExt w x (T, I) = (∏ i ∈ T, w i) * x (T, I) := rfl

lemma scaleExt_mulA (w : Fin s → K) (a : SqZeroAlg K s) (x : ExtMod K s n) :
    scaleExt w (ExtMod.mulA a x) = ExtMod.mulA (scaleAlg w a) (scaleExt w x) := by
  ext ⟨T, I⟩
  simp only [scaleExt_apply, ExtMod.mulA_apply, scaleAlg_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hprod : ∏ i ∈ T, w i = (∏ i ∈ T \ J, w i) * ∏ i ∈ J, w i :=
    (Finset.prod_sdiff (Finset.mem_powerset.mp hJ)).symm
  rw [hprod]
  ring

lemma scaleExt_eps (w : Fin s → K) (i : Fin n) (x : ExtMod K s n) :
    scaleExt w (ExtMod.eps i x) = ExtMod.eps i (scaleExt w x) := by
  ext ⟨T, I⟩
  simp only [scaleExt_apply, ExtMod.eps_apply]
  split_ifs <;> ring

lemma scaleExt_iota (w : Fin s → K) (i : Fin n) (x : ExtMod K s n) :
    scaleExt w (ExtMod.iota i x) = ExtMod.iota i (scaleExt w x) := by
  ext ⟨T, I⟩
  simp only [scaleExt_apply, ExtMod.iota_apply]
  split_ifs <;> ring

lemma scaleExt_isWeight (w : Fin s → K) {p : ℕ} {h : ℤ} {x : ExtMod K s n}
    (hx : ExtMod.IsWeight p h x) :
    ExtMod.IsWeight p h (scaleExt w x) := fun T I hne => by
  simp [hx T I hne]

lemma scaleExt_comp (w₁ w₂ : Fin s → K) (x : ExtMod K s n) :
    scaleExt w₁ (scaleExt w₂ x) = scaleExt (fun a => w₁ a * w₂ a) x := by
  ext ⟨T, I⟩
  simp only [scaleExt_apply, Finset.prod_mul_distrib, mul_assoc]

lemma scaleExt_one (x : ExtMod K s n) :
    scaleExt (fun _ => (1 : K)) x = x := by
  ext ⟨T, I⟩; simp

/-- Invertible coordinatewise rescaling equivalence on `ExtMod K s n`. -/
def scaleExtEquiv (v : Fin s → K) (hv : ∀ a, v a ≠ 0) :
    ExtMod K s n ≃ₗ[K] ExtMod K s n :=
  LinearEquiv.ofLinearMap (scaleExt (fun a => (v a)⁻¹)) (scaleExt v)
    (by
      ext x q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, scaleExt_comp]
      have h1 : (fun a => (v a)⁻¹ * v a) = fun _ => (1 : K) := by
        ext a; exact inv_mul_cancel₀ (hv a)
      rw [h1, scaleExt_one])
    (by
      ext x q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, scaleExt_comp]
      have h1 : (fun a => v a * (v a)⁻¹) = fun _ => (1 : K) := by
        ext a; exact mul_inv_cancel₀ (hv a)
      rw [h1, scaleExt_one])

end Rescale

/-! ### String decomposition of `SqZeroAlg K s` for `L_s = ∑ x_a` -/

section StringDecomp

/-- The standard sum of all variables `L_s = ∑_{a : Fin s} x_a` in `SqZeroAlg K s`. -/
def sumVar (K : Type*) [CommRing K] (s : ℕ) : SqZeroAlg K s :=
  SqZeroAlg.linForm (fun _ : Fin s => (1 : K))

/-- A homogeneous string decomposition of `SqZeroAlg K s` for multiplication by `sumVar K s`. -/
structure StringDecomp (K : Type*) [Field K] (p s : ℕ) where
  α : Type
  fin : Fintype α
  dec : DecidableEq α
  len : α → ℕ
  deg : α → ℕ
  gen : α → SqZeroAlg K s
  len_pos : ∀ q, 1 ≤ len q
  len_le : ∀ q, len q ≤ p
  deg_rel : ∀ q, len q < p → 2 * deg q + len q = s + 1
  gen_homog : ∀ q, (gen q).IsHomog (deg q)
  nilp : ∀ q, (sumVar K s) ^ (len q) * gen q = 0
  basis : Module.Basis (Σ q : α, Fin (len q)) K (SqZeroAlg K s)
  basis_apply : ∀ (q : α) (i : Fin (len q)),
    basis ⟨q, i⟩ = (sumVar K s) ^ (i : ℕ) * gen q

attribute [instance] StringDecomp.fin StringDecomp.dec

private lemma add_pow_of_sq_zero {R : Type*} [CommRing R] {z y : R} (hy : y * y = 0) :
    ∀ k : ℕ, (z + y) ^ k = z ^ k + (k : R) * z ^ (k - 1) * y
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      rw [pow_succ, add_pow_of_sq_zero hy (k + 1)]
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hsub2 : k + 2 - 1 = k + 1 := Nat.add_sub_cancel (k + 1) 1
      rw [hsub, hsub2]
      calc (z ^ (k + 1) + ((k + 1 : ℕ) : R) * z ^ k * y) * (z + y)
          = z ^ (k + 1) * z + z ^ (k + 1) * y + ((k + 1 : ℕ) : R) * (z ^ k * z) * y +
              ((k + 1 : ℕ) : R) * z ^ k * (y * y) := by ring
        _ = z ^ (k + 2) + ((k + 2 : ℕ) : R) * z ^ (k + 1) * y := by
              rw [hy, mul_zero, add_zero, ← pow_succ, ← pow_succ]
              push_cast; ring

private def sqZeroAlgEquivFun (K : Type*) [Field K] (s : ℕ) :
    SqZeroAlg K s ≃ₗ[K] (Finset (Fin s) → K) where
  toFun := SqZeroAlg.coeff
  invFun := SqZeroAlg.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private instance instFiniteDimensionalSqZeroAlg (K : Type*) [Field K] (s : ℕ) :
    FiniteDimensional K (SqZeroAlg K s) :=
  (sqZeroAlgEquivFun K s).symm.finiteDimensional

private lemma finrank_sqZeroAlg (K : Type*) [Field K] (s : ℕ) :
    Module.finrank K (SqZeroAlg K s) = 2 ^ s := by
  rw [(sqZeroAlgEquivFun K s).finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_finset, Fintype.card_fin]

private lemma basis_of_span_of_card_eq {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → V)
    (hspan : ∀ x : V, x ∈ Submodule.span K (Set.range v))
    (hcard : Fintype.card ι = Module.finrank K V) :
    ∃ b : Module.Basis ι K V, ∀ i, b i = v i := by
  let f : (ι → K) →ₗ[K] V :=
    { toFun := fun c => ∑ i : ι, c i • v i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := hspan x
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine ⟨fun j => if j = i then (1 : K) else 0, ?_⟩
      change ∑ j : ι, (if j = i then (1 : K) else 0) • v j = v i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i) h
    · exact ⟨0, map_zero f⟩
    · intro _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩; exact ⟨c₁ + c₂, by rw [map_add, h₁, h₂]⟩
    · intro r _ _ ⟨c, hc⟩; exact ⟨r • c, by rw [map_smul, hc]⟩
  have hnull := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at hnull
  have hker : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmem : c ∈ LinearMap.ker f := hc
    rw [hker, Submodule.mem_bot] at hmem
    exact fun i => congrFun hmem i
  have htop : (⊤ : Submodule K V) ≤ Submodule.span K (Set.range v) := fun x _ => hspan x
  exact ⟨Module.Basis.mk hli htop, fun i => Module.Basis.mk_apply hli htop i⟩

/-- Drop the last coordinate `Fin.last s` from a subset of `Fin (s + 1)`. -/
private def dropLast {s : ℕ} (T : Finset (Fin (s + 1))) : Finset (Fin s) :=
  Finset.univ.filter (fun k : Fin s => k.castSucc ∈ T)

private lemma mem_dropLast {s : ℕ} (T : Finset (Fin (s + 1))) (k : Fin s) :
    k ∈ dropLast T ↔ k.castSucc ∈ T := by
  simp [dropLast]

private lemma dropLast_map_castSucc {s : ℕ} (S : Finset (Fin s)) :
    dropLast (S.map Fin.castSuccEmb) = S := by
  ext k; simp [mem_dropLast]

private lemma map_castSucc_dropLast_of_notMem {s : ℕ} {T : Finset (Fin (s + 1))}
    (h : Fin.last s ∉ T) :
    (dropLast T).map Fin.castSuccEmb = T := by
  ext a
  simp only [Finset.mem_map, mem_dropLast, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro ha
    have hne : a ≠ Fin.last s := fun heq => h (heq ▸ ha)
    refine ⟨a.castPred hne, ?_, Fin.castSucc_castPred a hne⟩
    simpa [Fin.castSucc_castPred a hne] using ha

private lemma card_dropLast_of_notMem {s : ℕ} {T : Finset (Fin (s + 1))}
    (h : Fin.last s ∉ T) :
    (dropLast T).card = T.card := by
  rw [← Finset.card_map Fin.castSuccEmb, map_castSucc_dropLast_of_notMem h]

/-- Canonical algebra embedding `SqZeroAlg K s → SqZeroAlg K (s + 1)` on `Fin.castSucc`. -/
private def embAlg {K : Type*} [CommRing K] {s : ℕ} (a : SqZeroAlg K s) : SqZeroAlg K (s + 1) :=
  ⟨fun T => if Fin.last s ∈ T then 0 else a.coeff (dropLast T)⟩

private lemma embAlg_coeff {K : Type*} [CommRing K] {s : ℕ}
    (a : SqZeroAlg K s) (T : Finset (Fin (s + 1))) :
    (embAlg a).coeff T = if Fin.last s ∈ T then 0 else a.coeff (dropLast T) := rfl

private lemma embAlg_zero {K : Type*} [CommRing K] {s : ℕ} :
    embAlg (0 : SqZeroAlg K s) = 0 := by
  ext T; simp [embAlg_coeff]

private lemma embAlg_one {K : Type*} [CommRing K] {s : ℕ} :
    embAlg (1 : SqZeroAlg K s) = 1 := by
  ext T
  simp only [embAlg_coeff, SqZeroAlg.one_coeff]
  by_cases hlast : Fin.last s ∈ T
  · have hne : T ≠ ∅ := fun h => by subst h; simp at hlast
    simp [hlast, hne]
  · rw [ite_eq_right hlast]
    have hiff : dropLast T = ∅ ↔ T = ∅ := by
      constructor
      · intro h
        rw [← map_castSucc_dropLast_of_notMem hlast, h, Finset.map_empty]
      · intro h; subst h; simp [dropLast]
    by_cases hT : T = ∅
    · subst hT; simp [dropLast]
    · simp [hT, mt hiff.mp hT]

private lemma embAlg_add {K : Type*} [CommRing K] {s : ℕ} (a b : SqZeroAlg K s) :
    embAlg (a + b) = embAlg a + embAlg b := by
  ext T; simp only [embAlg_coeff, SqZeroAlg.add_coeff]; split_ifs <;> simp

private lemma embAlg_smul {K : Type*} [CommRing K] {s : ℕ} (r : K) (a : SqZeroAlg K s) :
    embAlg (r • a) = r • embAlg a := by
  ext T; simp only [embAlg_coeff, SqZeroAlg.smul_coeff]; split_ifs <;> simp

private lemma embAlg_mul {K : Type*} [CommRing K] {s : ℕ} (a b : SqZeroAlg K s) :
    embAlg (a * b) = embAlg a * embAlg b := by
  ext T
  simp only [embAlg_coeff, SqZeroAlg.mul_coeff]
  by_cases hlast : Fin.last s ∈ T
  · rw [ite_eq_left hlast]
    symm
    refine Finset.sum_eq_zero fun J hJ => ?_
    by_cases hJl : Fin.last s ∈ J
    · simp [hJl]
    · have hJs : Fin.last s ∈ T \ J := Finset.mem_sdiff.mpr ⟨hlast, hJl⟩
      simp [hJs]
  · rw [ite_eq_right hlast]
    refine Finset.sum_nbij' (fun I => I.map Fin.castSuccEmb) (fun J => dropLast J) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      rw [Finset.mem_powerset] at hI ⊢
      rw [← map_castSucc_dropLast_of_notMem hlast]
      exact Finset.map_subset_map.mpr hI
    · intro J hJ
      rw [Finset.mem_powerset] at hJ ⊢
      intro k hk
      exact (mem_dropLast T k).mpr (hJ ((mem_dropLast J k).mp hk))
    · intro I _; exact dropLast_map_castSucc I
    · intro J hJ
      have hJl : Fin.last s ∉ J := fun h => hlast (Finset.mem_powerset.mp hJ h)
      exact map_castSucc_dropLast_of_notMem hJl
    · intro I hI
      have hIl : Fin.last s ∉ I.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      have hSl : Fin.last s ∉ T \ I.map Fin.castSuccEmb :=
        fun h => hlast (Finset.mem_sdiff.mp h).1
      rw [ite_eq_right hIl, ite_eq_right hSl, dropLast_map_castSucc]
      have hsdiff : dropLast (T \ I.map Fin.castSuccEmb) = dropLast T \ I := by
        ext k; simp [mem_dropLast]
      rw [hsdiff]

private lemma embAlg_pow {K : Type*} [CommRing K] {s : ℕ} (a : SqZeroAlg K s) :
    ∀ k : ℕ, embAlg (a ^ k) = (embAlg a) ^ k
  | 0 => by simp [embAlg_one]
  | k + 1 => by rw [pow_succ, pow_succ, embAlg_mul, embAlg_pow a k]

private lemma embAlg_isHomog {K : Type*} [CommRing K] {s e : ℕ} {a : SqZeroAlg K s}
    (ha : a.IsHomog e) : (embAlg a).IsHomog e := by
  intro T hT
  rw [embAlg_coeff]
  split_ifs with hlast
  · rfl
  · apply ha
    rwa [card_dropLast_of_notMem hlast]

private lemma embAlg_sumVar_add_last {K : Type*} [CommRing K] (s : ℕ) :
    embAlg (sumVar K s) + SqZeroAlg.var (Fin.last s) = sumVar K (s + 1) := by
  ext T
  simp only [SqZeroAlg.add_coeff, embAlg_coeff, SqZeroAlg.var_coeff, sumVar]
  by_cases hcard : T.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [SqZeroAlg.linForm_coeff_singleton]
    by_cases ha : a = Fin.last s
    · subst ha; simp
    · have hnot : Fin.last s ∉ ({a} : Finset (Fin (s + 1))) := by simp [Ne.symm ha]
      have hdrop : dropLast ({a} : Finset (Fin (s + 1))) = {a.castPred ha} := by
        ext k
        simp only [mem_dropLast, Finset.mem_singleton]
        constructor
        · intro hk
          exact Fin.castSucc_injective s (hk.trans (Fin.castSucc_castPred a ha).symm)
        · rintro rfl
          exact Fin.castSucc_castPred a ha
      rw [ite_eq_right hnot, hdrop, SqZeroAlg.linForm_coeff_singleton]
      have hne : ({a} : Finset (Fin (s + 1))) ≠ {Fin.last s} := by simp [ha]
      simp [hne]
  · rw [SqZeroAlg.linForm_coeff_of_card_ne_one _ hcard]
    have hne : T ≠ {Fin.last s} := fun h => hcard (by rw [h, Finset.card_singleton])
    rw [ite_eq_right hne, add_zero]
    split_ifs with hlast
    · rfl
    · apply SqZeroAlg.linForm_coeff_of_card_ne_one
      rwa [card_dropLast_of_notMem hlast]

private lemma embAlg_mul_var_last_coeff {K : Type*} [CommRing K] {s : ℕ}
    (b : SqZeroAlg K s) (T : Finset (Fin (s + 1))) :
    (embAlg b * SqZeroAlg.var (Fin.last s)).coeff T =
      if Fin.last s ∈ T then b.coeff (dropLast T) else 0 := by
  rw [SqZeroAlg.mul_coeff]
  by_cases hlast : Fin.last s ∈ T
  · rw [ite_eq_left hlast]
    have hsub : T.erase (Fin.last s) ∈ T.powerset :=
      Finset.mem_powerset.mpr (Finset.erase_subset _ _)
    rw [Finset.sum_eq_single (T.erase (Fin.last s))]
    · have hsdiff : T \ T.erase (Fin.last s) = {Fin.last s} := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨haT, hnot⟩
          by_contra hne
          exact hnot ⟨hne, haT⟩
        · rintro rfl
          exact ⟨hlast, fun h => h.1 rfl⟩
      have hnot : Fin.last s ∉ T.erase (Fin.last s) := Finset.notMem_erase _ _
      have hdrop : dropLast (T.erase (Fin.last s)) = dropLast T := by
        ext k; simp [mem_dropLast, Fin.castSucc_ne_last]
      rw [embAlg_coeff, ite_eq_right hnot, hdrop, hsdiff, SqZeroAlg.var_coeff, ite_eq_left rfl,
          mul_one]
    · intro J hJ hne
      have hne1 : T \ J ≠ {Fin.last s} := by
        intro heq
        apply hne
        ext a
        simp only [Finset.mem_erase]
        constructor
        · intro haJ
          refine ⟨fun h => ?_, Finset.mem_powerset.mp hJ haJ⟩
          subst h
          have : Fin.last s ∈ T \ J := heq ▸ Finset.mem_singleton_self _
          exact (Finset.mem_sdiff.mp this).2 haJ
        · rintro ⟨hane, haT⟩
          by_contra haJ
          have : a ∈ T \ J := Finset.mem_sdiff.mpr ⟨haT, haJ⟩
          rw [heq, Finset.mem_singleton] at this
          exact hane this
      rw [SqZeroAlg.var_coeff, ite_eq_right hne1, mul_zero]
    · intro h; exact absurd hsub h
  · rw [ite_eq_right hlast]
    refine Finset.sum_eq_zero fun J _ => ?_
    have hne : T \ J ≠ {Fin.last s} := by
      intro heq
      have : Fin.last s ∈ T \ J := heq ▸ Finset.mem_singleton_self _
      exact hlast (Finset.mem_sdiff.mp this).1
    rw [SqZeroAlg.var_coeff, ite_eq_right hne, mul_zero]

private lemma sqZeroAlg_decomp_last {K : Type*} [CommRing K] {s : ℕ} (x : SqZeroAlg K (s + 1)) :
    x = embAlg ⟨fun S => x.coeff (S.map Fin.castSuccEmb)⟩ +
        embAlg ⟨fun S => x.coeff (insert (Fin.last s) (S.map Fin.castSuccEmb))⟩ *
          SqZeroAlg.var (Fin.last s) := by
  ext T
  rw [SqZeroAlg.add_coeff, embAlg_coeff, embAlg_mul_var_last_coeff]
  by_cases hlast : Fin.last s ∈ T
  · rw [ite_eq_left hlast, ite_eq_left hlast, zero_add]
    have hT : insert (Fin.last s) ((dropLast T).map Fin.castSuccEmb) = T := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_map, mem_dropLast, Fin.castSuccEmb_apply]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact hlast
        · exact hk
      · intro ha
        by_cases h : a = Fin.last s
        · exact Or.inl h
        · exact Or.inr ⟨a.castPred h, by simpa [Fin.castSucc_castPred a h] using ha,
            Fin.castSucc_castPred a h⟩
    dsimp only
    rw [hT]
  · rw [ite_eq_right hlast, ite_eq_right hlast, add_zero]
    dsimp only
    rw [map_castSucc_dropLast_of_notMem hlast]

/-- Base case `s = 0` of the string decomposition. -/
private def stringDecompZero (K : Type*) [Field K] {p : ℕ} (hp : p.Prime) :
    StringDecomp K p 0 := by
  have hspan : ∀ x : SqZeroAlg K 0,
      x ∈ Submodule.span K (Set.range (fun _ : Σ _ : Unit, Fin 1 => (1 : SqZeroAlg K 0))) := by
    intro x
    have hx : x = x.coeff ∅ • (1 : SqZeroAlg K 0) := by
      ext S
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      subst hS; simp
    rw [hx]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(), ⟨0, Nat.one_pos⟩⟩, rfl⟩)
  have hcard : Fintype.card (Σ _ : Unit, Fin 1) = Module.finrank K (SqZeroAlg K 0) := by
    rw [finrank_sqZeroAlg]; simp
  have hbas := basis_of_span_of_card_eq (fun _ : Σ _ : Unit, Fin 1 => (1 : SqZeroAlg K 0)) hspan hcard
  refine
    { α := Unit
      fin := inferInstance
      dec := inferInstance
      len := fun _ => 1
      deg := fun _ => 0
      gen := fun _ => 1
      len_pos := fun _ => le_rfl
      len_le := fun _ => hp.one_le
      deg_rel := fun _ _ => rfl
      gen_homog := fun _ => SqZeroAlg.IsHomog.one
      nilp := fun _ => by
        ext S
        have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
        subst hS
        simp [sumVar, SqZeroAlg.linForm]
      basis := Classical.choose hbas
      basis_apply := fun q i => by
        rw [Classical.choose_spec hbas ⟨q, i⟩]
        simp }

/-- Inductive step `s → s + 1` of the string decomposition. -/
private def stringDecompStep {K : Type*} [Field K] {p s : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p) (D : StringDecomp K p s) :
    StringDecomp K p (s + 1) := by
  let α' : Type := { x : D.α × Bool // x.2 = false ∨ D.len x.1 ≠ 1 }
  let z : SqZeroAlg K (s + 1) := embAlg (sumVar K s)
  let y : SqZeroAlg K (s + 1) := SqZeroAlg.var (Fin.last s)
  let w : SqZeroAlg K (s + 1) := sumVar K (s + 1)
  have hw : w = z + y := (embAlg_sumVar_add_last s).symm
  have hy2 : y * y = 0 := SqZeroAlg.var_mul_self (Fin.last s)
  let len' : α' → ℕ := fun x =>
    if x.1.2 = false then
      if D.len x.1.1 = p then p else D.len x.1.1 + 1
    else
      if D.len x.1.1 = p then p else D.len x.1.1 - 1
  let deg' : α' → ℕ := fun x =>
    if x.1.2 = false then D.deg x.1.1 else D.deg x.1.1 + 1
  let gen' : α' → SqZeroAlg K (s + 1) := fun x =>
    if x.1.2 = false then
      embAlg (D.gen x.1.1)
    else if D.len x.1.1 = p then
      embAlg (D.gen x.1.1) * y
    else
      z * embAlg (D.gen x.1.1) - ((D.len x.1.1 - 1 : ℕ) : K) • (embAlg (D.gen x.1.1) * y)
  have hlen_pos : ∀ x : α', 1 ≤ len' x := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [len']
    cases b with
    | false =>
        simp only [ite_true]
        split_ifs
        · exact hp.one_le
        · have := D.len_pos q; omega
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        have hne1 : D.len q ≠ 1 := by
          rcases hx with h | h
          · exact nomatch h
          · exact h
        split_ifs
        · exact hp.one_le
        · have := D.len_pos q; omega
  have hlen_le : ∀ x : α', len' x ≤ p := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [len']
    cases b with
    | false =>
        simp only [ite_true]
        split_ifs with hq
        · exact le_rfl
        · have := D.len_le q; omega
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        split_ifs with hq
        · exact le_rfl
        · have := D.len_le q; omega
  have hdeg_rel : ∀ x : α', len' x < p → 2 * deg' x + len' x = (s + 1) + 1 := by
    intro ⟨⟨q, b⟩, hx⟩ hlt
    dsimp only [len', deg'] at hlt ⊢
    cases b with
    | false =>
        simp only [ite_true] at hlt ⊢
        split_ifs at hlt ⊢ with hq
        · omega
        · have hqlt : D.len q < p := by have := D.len_le q; omega
          have := D.deg_rel q hqlt
          omega
    | true =>
        simp only [Bool.true_eq_false, ite_false] at hlt ⊢
        have hne1 : D.len q ≠ 1 := by
          rcases hx with h | h
          · exact nomatch h
          · exact h
        split_ifs at hlt ⊢ with hq
        · omega
        · have hqlt : D.len q < p := by have := D.len_le q; omega
          have hrel := D.deg_rel q hqlt
          have hpos := D.len_pos q
          omega
  have hgen_homog : ∀ x : α', (gen' x).IsHomog (deg' x) := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [gen', deg']
    cases b with
    | false =>
        simp only [ite_true]
        exact embAlg_isHomog (D.gen_homog q)
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        have hy_hom : y.IsHomog 1 := by
          intro T hT
          simp only [y, SqZeroAlg.var_coeff]
          have hne : T ≠ {Fin.last s} := fun h => hT (by rw [h, Finset.card_singleton])
          simp [hne]
        have hz_hom : z.IsHomog 1 := embAlg_isHomog (SqZeroAlg.IsHomog.linForm _)
        split_ifs with hq
        · exact (embAlg_isHomog (D.gen_homog q)).mul hy_hom
        · have h1 : (z * embAlg (D.gen q)).IsHomog (D.deg q + 1) := by
            have hmul := hz_hom.mul (embAlg_isHomog (D.gen_homog q))
            simpa [Nat.add_comm] using hmul
          have h2 : (((D.len q - 1 : ℕ) : K) • (embAlg (D.gen q) * y)).IsHomog (D.deg q + 1) :=
            ((embAlg_isHomog (D.gen_homog q)).mul hy_hom).smul _
          rw [sub_eq_add_neg]
          exact h1.add h2.neg
  -- Key algebraic identity for `w ^ k * gen₂` on the second child string
  have hpow_gen2 : ∀ (q : D.α) (k : ℕ),
      w ^ k * (z * embAlg (D.gen q) - ((D.len q - 1 : ℕ) : K) • (embAlg (D.gen q) * y)) =
        z ^ (k + 1) * embAlg (D.gen q) +
          ((k : K) - ((D.len q - 1 : ℕ) : K)) • (z ^ k * embAlg (D.gen q) * y) := by
    intro q k
    rw [hw, add_pow_of_sq_zero hy2 k]
    cases k with
    | zero =>
        simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul, zero_add, pow_one,
          neg_smul, sub_eq_add_neg]
    | succ m =>
        have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
        rw [hsub, Algebra.smul_def, Algebra.smul_def, map_sub]
        have h1 : (((m + 1 : ℕ) : SqZeroAlg K (s + 1))) =
            algebraMap K (SqZeroAlg K (s + 1)) ((m + 1 : ℕ) : K) :=
          (map_natCast (algebraMap K (SqZeroAlg K (s + 1))) (m + 1)).symm
        calc (z ^ (m + 1) + ((m + 1 : ℕ) : SqZeroAlg K (s + 1)) * z ^ m * y) *
              (z * embAlg (D.gen q) - algebraMap K _ ((D.len q - 1 : ℕ) : K) * (embAlg (D.gen q) * y))
            = z ^ (m + 1) * z * embAlg (D.gen q) +
              (algebraMap K _ ((m + 1 : ℕ) : K) - algebraMap K _ ((D.len q - 1 : ℕ) : K)) *
                (z ^ (m + 1) * embAlg (D.gen q) * y) -
              algebraMap K _ ((m + 1 : ℕ) : K) * algebraMap K _ ((D.len q - 1 : ℕ) : K) *
                z ^ m * embAlg (D.gen q) * (y * y) := by
                  rw [h1, pow_succ z m]; ring
          _ = z ^ (m + 1 + 1) * embAlg (D.gen q) +
              (algebraMap K _ ((m + 1 : ℕ) : K) - algebraMap K _ ((D.len q - 1 : ℕ) : K)) *
                (z ^ (m + 1) * embAlg (D.gen q) * y) := by
                  rw [hy2, mul_zero, sub_zero, ← pow_succ z (m + 1)]
  have hnilp_z : ∀ q : D.α, z ^ (D.len q) * embAlg (D.gen q) = 0 := by
    intro q
    rw [← embAlg_pow, ← embAlg_mul, D.nilp q, embAlg_zero]
  have hwp : w ^ p = 0 := SqZeroAlg.linForm_pow_char_eq_zero hp (fun _ : Fin (s + 1) => (1 : K))
  have hnilp : ∀ x : α', w ^ (len' x) * gen' x = 0 := by
    intro ⟨⟨q, b⟩, hx⟩
    dsimp only [len', gen']
    cases b with
    | false =>
        simp only [ite_true]
        split_ifs with hq
        · rw [hwp, zero_mul]
        · rw [hw, add_pow_of_sq_zero hy2 (D.len q + 1)]
          have hsub : D.len q + 1 - 1 = D.len q := Nat.add_sub_cancel _ 1
          rw [hsub, add_mul, pow_succ', mul_assoc, hnilp_z q, mul_zero, zero_add]
          calc ((D.len q + 1 : ℕ) : SqZeroAlg K (s + 1)) * z ^ D.len q * y * embAlg (D.gen q)
              = ((D.len q + 1 : ℕ) : SqZeroAlg K (s + 1)) * y * (z ^ D.len q * embAlg (D.gen q)) := by ring
            _ = 0 := by rw [hnilp_z q, mul_zero]
    | true =>
        simp only [Bool.true_eq_false, ite_false]
        have hne1 : D.len q ≠ 1 := by
          rcases hx with h | h
          · exact nomatch h
          · exact h
        split_ifs with hq
        · rw [hwp, zero_mul]
        · rw [hpow_gen2 q (D.len q - 1)]
          have hpos := D.len_pos q
          have hadd : D.len q - 1 + 1 = D.len q := by omega
          rw [hadd, hnilp_z q, sub_self, zero_smul, add_zero]
  -- Now define the family of candidate basis vectors
  let vec : (Σ x : α', Fin (len' x)) → SqZeroAlg K (s + 1) :=
    fun p => w ^ (p.2 : ℕ) * gen' p.1
  let sp : Submodule K (SqZeroAlg K (s + 1)) := Submodule.span K (Set.range vec)
  have hmem_vec : ∀ (x : α') (i : Fin (len' x)), w ^ (i : ℕ) * gen' x ∈ sp :=
    fun x i => Submodule.subset_span ⟨⟨x, i⟩, rfl⟩
  -- Every block `{z^k * emb g, z^k * emb g * y}` lies in `sp`
  have hblock : ∀ (q : D.α) (k : Fin (D.len q)),
      z ^ (k : ℕ) * embAlg (D.gen q) ∈ sp ∧ z ^ (k : ℕ) * embAlg (D.gen q) * y ∈ sp := by
    intro q
    let x0 : α' := ⟨(q, false), Or.inl rfl⟩
    by_cases hqp : D.len q = p
    · -- Case `len q = p`: two length-p strings
      have hne1 : D.len q ≠ 1 := by omega
      let x1 : α' := ⟨(q, true), Or.inr hne1⟩
      have hlen0 : len' x0 = p := by simp [len', x0, hqp]
      have hlen1 : len' x1 = p := by simp [len', x1, hqp]
      have hgen0 : gen' x0 = embAlg (D.gen q) := by simp [gen', x0]
      have hgen1 : gen' x1 = embAlg (D.gen q) * y := by simp [gen', x1, hqp]
      have hwy : ∀ k : Fin (D.len q), z ^ (k : ℕ) * embAlg (D.gen q) * y ∈ sp := by
        intro k
        have hk : (k : ℕ) < len' x1 := by omega
        have hm := hmem_vec x1 ⟨k, hk⟩
        rw [hgen1, hw, add_pow_of_sq_zero hy2 (k : ℕ)] at hm
        have heq : (z ^ (k : ℕ) + ((k : ℕ) : SqZeroAlg K (s + 1)) * z ^ ((k : ℕ) - 1) * y) *
            (embAlg (D.gen q) * y) = z ^ (k : ℕ) * embAlg (D.gen q) * y := by
          calc _ = z ^ (k : ℕ) * embAlg (D.gen q) * y +
                ((k : ℕ) : SqZeroAlg K (s + 1)) * z ^ ((k : ℕ) - 1) * embAlg (D.gen q) * (y * y) := by ring
            _ = z ^ (k : ℕ) * embAlg (D.gen q) * y := by rw [hy2, mul_zero, add_zero]
        rwa [heq] at hm
      intro k
      refine ⟨?_, hwy k⟩
      have hk0 : (k : ℕ) < len' x0 := by omega
      have hm := hmem_vec x0 ⟨k, hk0⟩
      rw [hgen0, hw, add_pow_of_sq_zero hy2 (k : ℕ)] at hm
      cases hk : (k : ℕ) with
      | zero => simpa [hk] using hm
      | succ m =>
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [hk, hsub] at hm
          have hmlt : m < D.len q := by omega
          have hmy := hwy ⟨m, hmlt⟩
          have hsmul : ((m + 1 : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) ∈ sp :=
            sp.smul_mem _ hmy
          have hdiff := sp.sub_mem hm hsmul
          have heq : (z ^ (m + 1) + ((m + 1 : ℕ) : SqZeroAlg K (s + 1)) * z ^ m * y) * embAlg (D.gen q) -
              ((m + 1 : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) =
              z ^ (m + 1) * embAlg (D.gen q) := by
            rw [Algebra.smul_def, map_natCast]; ring
          rwa [heq] at hdiff
    · -- Case `len q < p`
      have hqlt : D.len q < p := by have := D.len_le q; omega
      have hlen0 : len' x0 = D.len q + 1 := by simp [len', x0, hqp]
      have hgen0 : gen' x0 = embAlg (D.gen q) := by simp [gen', x0]
      have hq_ne0 : ((D.len q : ℕ) : K) ≠ 0 := by
        intro hz
        have hdvd : p ∣ D.len q := (CharP.cast_eq_zero_iff K p (D.len q)).mp hz
        have hpos := D.len_pos q
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      by_cases hq1 : D.len q = 1
      · -- Subcase `len q = 1`
        intro k
        have hk0 : (k : ℕ) = 0 := by omega
        rw [hk0, pow_zero, one_mul]
        have hm0 := hmem_vec x0 ⟨0, by omega⟩
        have hm1 := hmem_vec x0 ⟨1, by omega⟩
        rw [hgen0, pow_zero, one_mul] at hm0
        rw [hgen0, pow_one, hw, add_mul] at hm1
        have hz0 : z * embAlg (D.gen q) = 0 := by
          have := hnilp_z q
          rw [hq1, pow_one] at this
          exact this
        rw [hz0, zero_add, mul_comm y] at hm1
        exact ⟨hm0, hm1⟩
      · -- Subcase `2 ≤ len q < p`
        let x1 : α' := ⟨(q, true), Or.inr hq1⟩
        have hlen1 : len' x1 = D.len q - 1 := by simp [len', x1, hqp]
        have hgen1 : gen' x1 =
            z * embAlg (D.gen q) - ((D.len q - 1 : ℕ) : K) • (embAlg (D.gen q) * y) := by
          simp [gen', x1, hqp]
        -- First show `z^m * emb g * y ∈ sp` for all `m < len q`
        have hwy : ∀ m : ℕ, m < D.len q → z ^ m * embAlg (D.gen q) * y ∈ sp := by
          intro m hm_lt
          by_cases htop : m = D.len q - 1
          · -- Top degree: from `w^(len q) * emb g = (len q) • (z^(len q - 1) * emb g * y)`
            have hm0 := hmem_vec x0 ⟨D.len q, by omega⟩
            rw [hgen0, hw, add_pow_of_sq_zero hy2 (D.len q)] at hm0
            have heq : (z ^ D.len q + ((D.len q : ℕ) : SqZeroAlg K (s + 1)) * z ^ (D.len q - 1) * y) *
                embAlg (D.gen q) = ((D.len q : ℕ) : K) • (z ^ (D.len q - 1) * embAlg (D.gen q) * y) := by
              rw [add_mul, hnilp_z q, zero_add, Algebra.smul_def, map_natCast]; ring
            rw [heq] at hm0
            have hscaled := sp.smul_mem (((D.len q : ℕ) : K)⁻¹) hm0
            rw [smul_smul, inv_mul_cancel₀ hq_ne0, one_smul] at hscaled
            rwa [htop]
          · -- Intermediate degree `m < len q - 1`: combine `x0` at `m+1` and `x1` at `m`
            have hm1_lt : m + 1 < len' x0 := by omega
            have hm2_lt : m < len' x1 := by omega
            have hu1 := hmem_vec x0 ⟨m + 1, hm1_lt⟩
            have hu2 := hmem_vec x1 ⟨m, hm2_lt⟩
            rw [hgen0, hw, add_pow_of_sq_zero hy2 (m + 1), Nat.add_sub_cancel] at hu1
            rw [hgen1, hpow_gen2 q m] at hu2
            have hdiff := sp.sub_mem hu1 hu2
            have hcoeff : (((m + 1 : ℕ) : K) - ((m : K) - ((D.len q - 1 : ℕ) : K))) =
                ((D.len q : ℕ) : K) := by
              have hpos := D.len_pos q
              rw [Nat.cast_sub hpos]; push_cast; ring
            have heq :
                (z ^ (m + 1) + ((m + 1 : ℕ) : SqZeroAlg K (s + 1)) * z ^ m * y) * embAlg (D.gen q) -
                (z ^ (m + 1) * embAlg (D.gen q) +
                  ((m : K) - ((D.len q - 1 : ℕ) : K)) • (z ^ m * embAlg (D.gen q) * y)) =
                ((D.len q : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) := by
              rw [← hcoeff]
              simp only [Algebra.smul_def, map_sub, map_natCast]
              ring
            rw [heq] at hdiff
            have hscaled := sp.smul_mem (((D.len q : ℕ) : K)⁻¹) hdiff
            rwa [smul_smul, inv_mul_cancel₀ hq_ne0, one_smul] at hscaled
        intro k
        refine ⟨?_, hwy k k.2⟩
        cases hk : (k : ℕ) with
        | zero =>
            have hm0 := hmem_vec x0 ⟨0, by omega⟩
            simpa [hgen0, hk] using hm0
        | succ m =>
            have hmlt : m < D.len q := by omega
            have hu1 := hmem_vec x0 ⟨m + 1, by omega⟩
            rw [hgen0, hw, add_pow_of_sq_zero hy2 (m + 1), Nat.add_sub_cancel] at hu1
            have hmy := sp.smul_mem ((m + 1 : ℕ) : K) (hwy m hmlt)
            have hdiff := sp.sub_mem hu1 hmy
            have heq : (z ^ (m + 1) + ((m + 1 : ℕ) : SqZeroAlg K (s + 1)) * z ^ m * y) * embAlg (D.gen q) -
                ((m + 1 : ℕ) : K) • (z ^ m * embAlg (D.gen q) * y) =
                z ^ (m + 1) * embAlg (D.gen q) := by
              rw [Algebra.smul_def, map_natCast]; ring
            rwa [heq] at hdiff
  -- Hence `sp = ⊤`!
  have hspan : ∀ a : SqZeroAlg K (s + 1), a ∈ sp := by
    have hemb_mem : ∀ u : SqZeroAlg K s, embAlg u ∈ sp ∧ embAlg u * y ∈ sp := by
      intro u
      have hu : u = ∑ idx : Σ q : D.α, Fin (D.len q), (D.basis.repr u idx) • D.basis idx :=
        (D.basis.sum_repr u).symm
      rw [hu]
      have hsum1 : embAlg (∑ idx : Σ q : D.α, Fin (D.len q), (D.basis.repr u idx) • D.basis idx) =
          ∑ idx : Σ q : D.α, Fin (D.len q), (D.basis.repr u idx) • (z ^ (idx.2 : ℕ) * embAlg (D.gen idx.1)) := by
        have hlin : ∀ (t : Finset (Σ q : D.α, Fin (D.len q)))
            (f : (Σ q : D.α, Fin (D.len q)) → SqZeroAlg K s),
            embAlg (∑ i ∈ t, f i) = ∑ i ∈ t, embAlg (f i) := by
          intro t f
          induction t using Finset.induction_on with
          | empty => simp [embAlg_zero]
          | insert a t ha ih => rw [Finset.sum_insert ha, embAlg_add, ih, Finset.sum_insert ha]
        rw [hlin]
        refine Finset.sum_congr rfl fun ⟨q, k⟩ _ => ?_
        rw [embAlg_smul, D.basis_apply, embAlg_mul, embAlg_pow]
      rw [hsum1]
      refine ⟨Submodule.sum_mem sp fun ⟨q, k⟩ _ => Submodule.smul_mem sp _ (hblock q k).1, ?_⟩
      rw [Finset.sum_mul]
      refine Submodule.sum_mem sp fun ⟨q, k⟩ _ => ?_
      rw [smul_mul_assoc]
      exact Submodule.smul_mem sp _ (hblock q k).2
    intro a
    rw [sqZeroAlg_decomp_last a]
    exact sp.add_mem (hemb_mem _).1 (hemb_mem _).2
  -- Cardinality of the new index type equals `2^(s + 1)`
  have hcard : Fintype.card (Σ x : α', Fin (len' x)) = Module.finrank K (SqZeroAlg K (s + 1)) := by
    rw [Fintype.card_sigma, finrank_sqZeroAlg]
    simp only [Fintype.card_fin]
    have hDcard : ∑ q : D.α, D.len q = 2 ^ s := by
      have h1 := Module.finrank_eq_card_basis D.basis
      rw [finrank_sqZeroAlg, Fintype.card_sigma] at h1
      simpa using h1.symm
    have hsum : ∑ x : α', len' x = ∑ q : D.α, 2 * D.len q := by
      let g : D.α × Bool → ℕ := fun p =>
        if hp_mem : p.2 = false ∨ D.len p.1 ≠ 1 then len' ⟨p, hp_mem⟩ else 0
      have h0 : ∑ x : α', len' x = ∑ x : α', g x.1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [g]
        rw [dite_eq_left x.2]
      have h1 : ∑ x : α', len' x = ∑ p : D.α × Bool, g p := by
        rw [h0, ← Finset.sum_subtype (Finset.univ.filter fun p : D.α × Bool => p.2 = false ∨ D.len p.1 ≠ 1)]
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [g]
          split_ifs <;> rfl
        · intro p; simp
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_bool]
      dsimp only [g, len']
      by_cases hqp : D.len q = p
      · have hne1 : D.len q ≠ 1 := by omega
        have hcond : (q, true).2 = false ∨ D.len (q, true).1 ≠ 1 := Or.inr hne1
        rw [dite_eq_left hcond, dite_eq_left (Or.inl rfl)]
        simp only [Bool.true_eq_false, ite_false, ite_true, hqp]
        omega
      · by_cases hq1 : D.len q = 1
        · have hnot : ¬((q, true).2 = false ∨ D.len (q, true).1 ≠ 1) := by
            simp [hq1]
          rw [dite_eq_right hnot, dite_eq_left (Or.inl rfl)]
          simp only [ite_true]
          rw [ite_eq_right hqp, hq1]
        · have hpos := D.len_pos q
          have hcond : (q, true).2 = false ∨ D.len (q, true).1 ≠ 1 := Or.inr hq1
          rw [dite_eq_left hcond, dite_eq_left (Or.inl rfl)]
          simp only [Bool.true_eq_false, ite_false, ite_true, ite_eq_right hqp]
          omega
    rw [hsum, ← Finset.mul_sum, hDcard, pow_succ, mul_comm]
  have hbas := basis_of_span_of_card_eq vec hspan hcard
  refine
    { α := α'
      fin := inferInstance
      dec := inferInstance
      len := len'
      deg := deg'
      gen := gen'
      len_pos := hlen_pos
      len_le := hlen_le
      deg_rel := hdeg_rel
      gen_homog := hgen_homog
      nilp := hnilp
      basis := Classical.choose hbas
      basis_apply := fun x i => Classical.choose_spec hbas ⟨x, i⟩ }

/-- Every `SqZeroAlg K s` admits a homogeneous string decomposition for `sumVar K s`. -/
def existsStringDecomp (K : Type*) [Field K] {p : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p) : ∀ s : ℕ, StringDecomp K p s
  | 0 => stringDecompZero K hp
  | s + 1 => stringDecompStep hp hp2 (existsStringDecomp K hp hp2 s)

end StringDecomp

/-! ### Lemma 5: Cohomology vanishing in one direction -/

section Lemma5

variable {K : Type*} [Field K] {p s : ℕ}

/-- Degree-`e` homogeneous projection on `SqZeroAlg K s`. -/
private def homogProj (e : ℕ) : SqZeroAlg K s →ₗ[K] SqZeroAlg K s where
  toFun a := ⟨fun T => if T.card = e then a.coeff T else 0⟩
  map_add' a b := by ext T; simp only [SqZeroAlg.add_coeff]; split_ifs <;> simp
  map_smul' r a := by ext T; simp only [SqZeroAlg.smul_coeff, RingHom.id_apply]; split_ifs <;> simp

private lemma homogProj_of_isHomog {e d : ℕ} {a : SqZeroAlg K s} (ha : a.IsHomog d) :
    homogProj e a = if d = e then a else 0 := by
  ext T
  by_cases hde : d = e
  · subst hde
    rw [ite_eq_left rfl]
    change (if T.card = d then a.coeff T else 0) = a.coeff T
    by_cases hT : T.card = d
    · simp [hT]
    · rw [ite_eq_right hT, ha T hT]
  · rw [ite_eq_right hde]
    change (if T.card = e then a.coeff T else 0) = 0
    split_ifs with hT
    · exact ha T (by omega)
    · rfl

private lemma stringDecomp_basis_isHomog (SD : StringDecomp K p s) (q : SD.α) (i : Fin (SD.len q)) :
    (SD.basis ⟨q, i⟩).IsHomog (SD.deg q + (i : ℕ)) := by
  rw [SD.basis_apply, Nat.add_comm]
  have h1 : ((sumVar K s) ^ (i : ℕ)).IsHomog (i : ℕ) := by
    dsimp only [sumVar]
    simpa [mul_one] using (SqZeroAlg.IsHomog.linForm (fun _ : Fin s => (1 : K))).pow (i : ℕ)
  exact h1.mul (SD.gen_homog q)

private lemma basis_sum_eq_zero_coord {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι K V) (f : ι → K) (h : ∑ i : ι, f i • B i = 0) (i : ι) :
    f i = 0 :=
  Fintype.linearIndependent_iff.mp B.linearIndependent f h i

private lemma stringDecomp_repr_eq_zero_of_coeff_zero (SD : StringDecomp K p s)
    (a : SqZeroAlg K s) (d : ℕ) (ha : ∀ T : Finset (Fin s), T.card = d → a.coeff T = 0)
    (q : SD.α) (i : Fin (SD.len q)) (hdeg : SD.deg q + (i : ℕ) = d) :
    SD.basis.repr a ⟨q, i⟩ = 0 := by
  have hproj0 : homogProj d a = 0 := by
    ext T
    change (if T.card = d then a.coeff T else 0) = 0
    split_ifs with hT
    · exact ha T hT
    · rfl
  have hsum :
      ∑ idx : Σ q : SD.α, Fin (SD.len q),
        (if SD.deg idx.1 + (idx.2 : ℕ) = d then SD.basis.repr a idx else 0) • SD.basis idx = 0 := by
    rw [← hproj0]
    conv_rhs => rw [← SD.basis.sum_repr a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_smul, homogProj_of_isHomog (stringDecomp_basis_isHomog SD idx.1 idx.2)]
    split_ifs <;> simp
  have hc := basis_sum_eq_zero_coord SD.basis _ hsum ⟨q, i⟩
  simpa [hdeg] using hc

private lemma stringDecomp_mul_pow_eq_zero (SD : StringDecomp K p s)
    (q : SD.α) {k : ℕ} (hk : SD.len q ≤ k) :
    (sumVar K s) ^ k * SD.gen q = 0 := by
  have heq : k = (k - SD.len q) + SD.len q := by omega
  rw [heq, pow_add, mul_assoc, SD.nilp q, mul_zero]

private lemma fin1_finset_cases (I : Finset (Fin 1)) : I = ∅ ∨ I = {0} := by
  by_cases h0 : (0 : Fin 1) ∈ I
  · right
    ext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha; simp [h0]
  · left
    ext a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha; simp [h0]

/-- Lemma 5 in the normalized case `v = fun _ => 1`. -/
private theorem lemma5_normalized [CharP K p] (hp : p.Prime) (hp2 : 2 < p)
    (h : ℤ) (hh : h < (s : ℤ)) :
    CohomVanishes p (ExtMod.koszulDiff p (fun (_ : Fin 1) => fun _ : Fin s => (1 : K))
      (fun _ => (1 : K))) h := by
  let L : SqZeroAlg K s := sumVar K s
  let D := ExtMod.koszulDiff p (fun (_ : Fin 1) => fun _ : Fin s => (1 : K)) (fun _ => (1 : K))
  let SD := existsStringDecomp K hp hp2 s
  let B := SD.basis
  intro x ⟨hx_wt, hx_cyc⟩
  -- Split `x : ExtMod K s 1` into its degree-0 and degree-1 exterior parts
  let a : SqZeroAlg K s := ⟨fun T => x (T, ∅)⟩
  let b : SqZeroAlg K s := ⟨fun T => x (T, {0})⟩
  have hD_apply : ∀ (u : ExtMod K s 1) (T : Finset (Fin s)),
      D u (T, ∅) = (L ^ (p - 1) * ⟨fun S => u (S, {0})⟩).coeff T ∧
      D u (T, {0}) = (L * ⟨fun S => u (S, ∅)⟩).coeff T := by
    intro u T
    have hD0 : D u = ExtMod.mulA L (ExtMod.eps 0 u) + ExtMod.mulA (L ^ (p - 1)) (ExtMod.iota 0 u) := by
      dsimp only [D]
      rw [ExtMod.koszulDiff_apply]
      simp [L, sumVar]
    rw [hD0]
    have hsign0 : ∀ I : Finset (Fin 1), ExtMod.extSign (0 : Fin 1) I = 1 := by
      intro I
      unfold ExtMod.extSign
      have : I.filter (· < (0 : Fin 1)) = ∅ := by
        ext k; simp
      rw [this, Finset.card_empty, pow_zero]
    have hins0 : insert (0 : Fin 1) ∅ = ({0} : Finset (Fin 1)) := rfl
    constructor
    · simp only [Pi.add_apply, ExtMod.mulA_apply, ExtMod.eps_apply, ExtMod.iota_apply,
        Finset.notMem_empty, ite_false, mul_zero, Finset.sum_const_zero, zero_add,
        not_false_eq_true, ite_true, hsign0, Int.cast_one, one_mul, hins0,
        SqZeroAlg.mul_coeff]
    · simp only [Pi.add_apply, ExtMod.mulA_apply, ExtMod.eps_apply, ExtMod.iota_apply,
        Finset.mem_singleton_self, ite_true, hsign0, Int.cast_one, one_mul, Finset.erase_singleton,
        not_true_eq_false, ite_false, mul_zero, Finset.sum_const_zero, add_zero,
        SqZeroAlg.mul_coeff]
  have hLa : L * a = 0 := by
    ext T
    have := (hD_apply x T).2
    rw [hx_cyc] at this
    exact this.symm
  have hLpb : L ^ (p - 1) * b = 0 := by
    ext T
    have := (hD_apply x T).1
    rw [hx_cyc] at this
    exact this.symm
  -- Basis coordinates of `a` and `b`
  let c0 := B.repr a
  let c1 := B.repr b
  -- Homogeneity constraints on `c0` and `c1`
  have hc0_wt : ∀ (q : SD.α) (i : Fin (SD.len q)),
      2 * ((SD.deg q + (i : ℕ) : ℕ) : ℤ) ≠ h → c0 ⟨q, i⟩ = 0 := by
    intro q i hne
    refine stringDecomp_repr_eq_zero_of_coeff_zero SD a (SD.deg q + (i : ℕ)) (fun T hT => ?_) q i rfl
    apply hx_wt T ∅
    unfold ExtMod.elemWeight
    simpa [hT] using hne
  have hc1_wt : ∀ (q : SD.α) (i : Fin (SD.len q)),
      2 * ((SD.deg q + (i : ℕ) : ℕ) : ℤ) + ((p : ℤ) - 2) ≠ h → c1 ⟨q, i⟩ = 0 := by
    intro q i hne
    refine stringDecomp_repr_eq_zero_of_coeff_zero SD b (SD.deg q + (i : ℕ)) (fun T hT => ?_) q i rfl
    apply hx_wt T {0}
    unfold ExtMod.elemWeight
    simpa [hT] using hne
  -- Compute `L * (∑ idx, f idx • B idx)` in the string basis
  have hmulL : ∀ (f : (Σ q : SD.α, Fin (SD.len q)) → K),
      L * (∑ idx, f idx • B idx) =
        ∑ idx : Σ q : SD.α, Fin (SD.len q),
          (if hi : 0 < (idx.2 : ℕ) then f ⟨idx.1, ⟨(idx.2 : ℕ) - 1, by omega⟩⟩ else 0) • B idx := by
    intro f
    rw [Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hstep : ∀ j : Fin (SD.len q),
        L * (f ⟨q, j⟩ • B ⟨q, j⟩) =
          if hj : (j : ℕ) + 1 < SD.len q then f ⟨q, j⟩ • B ⟨q, ⟨(j : ℕ) + 1, hj⟩⟩ else 0 := by
      intro j
      rw [mul_smul_comm, SD.basis_apply, ← mul_assoc, ← pow_succ']
      split_ifs with hj
      · rw [SD.basis_apply]
      · have hge : SD.len q ≤ (j : ℕ) + 1 := by omega
        rw [stringDecomp_mul_pow_eq_zero SD q hge, smul_zero]
    simp_rw [hstep]
    have hR_split : ∑ i : Fin (SD.len q),
        (if hi : 0 < (i : ℕ) then f ⟨q, ⟨(i : ℕ) - 1, by omega⟩⟩ else 0) • B ⟨q, i⟩ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (SD.len q) => 0 < (i : ℕ)),
        f ⟨q, ⟨(i : ℕ) - 1, by omega⟩⟩ • B ⟨q, i⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hR_split]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (SD.len q) => (j : ℕ) + 1 < SD.len q)]
    have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin (SD.len q) => ¬((j : ℕ) + 1 < SD.len q)),
        (if hj : (j : ℕ) + 1 < SD.len q then f ⟨q, j⟩ • B ⟨q, ⟨(j : ℕ) + 1, hj⟩⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      exact dite_eq_right (Finset.mem_filter.mp hj).2
    rw [hrest, add_zero]
    refine Finset.sum_nbij'
      (fun j => if hj : (j : ℕ) + 1 < SD.len q then ⟨(j : ℕ) + 1, hj⟩ else ⟨0, by have := SD.len_pos q; omega⟩)
      (fun i => ⟨(i : ℕ) - 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      rw [dite_eq_left hlt]
      simp
    · intro i hi
      have hpos := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      rw [dite_eq_left hlt]
      ext; simp
    · intro i hi
      have hpos := (Finset.mem_filter.mp hi).2
      have hlt : (i : ℕ) - 1 + 1 < SD.len q := by omega
      rw [dite_eq_left hlt]
      ext; dsimp only; omega
    · intro j hj
      have hlt := (Finset.mem_filter.mp hj).2
      rw [dite_eq_left hlt, dite_eq_left hlt]
      have hfin : (⟨(⟨(j : ℕ) + 1, hlt⟩ : Fin (SD.len q)) - 1, by omega⟩ : Fin (SD.len q)) = j := by
        ext; simp
      rw [hfin]
  -- Compute `L^(p - 1) * (∑ idx, f idx • B idx)` in the string basis
  have hmulLp : ∀ (f : (Σ q : SD.α, Fin (SD.len q)) → K),
      L ^ (p - 1) * (∑ idx, f idx • B idx) =
        ∑ idx : Σ q : SD.α, Fin (SD.len q),
          (if hq : SD.len idx.1 = p ∧ (idx.2 : ℕ) = p - 1 then
            f ⟨idx.1, ⟨0, by have := SD.len_pos idx.1; omega⟩⟩
          else 0) • B idx := by
    intro f
    rw [Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hstep : ∀ j : Fin (SD.len q),
        L ^ (p - 1) * (f ⟨q, j⟩ • B ⟨q, j⟩) =
          if hj : SD.len q = p ∧ (j : ℕ) = 0 then
            f ⟨q, j⟩ • B ⟨q, ⟨p - 1, by omega⟩⟩
          else 0 := by
      intro j
      rw [mul_smul_comm, SD.basis_apply, ← mul_assoc, ← pow_add]
      split_ifs with hj
      · rw [SD.basis_apply]
        congr 1
        simp [hj.2, L]
      · have hge : SD.len q ≤ p - 1 + (j : ℕ) := by
          have hle := SD.len_le q
          by_cases hqp : SD.len q = p
          · have hjne : (j : ℕ) ≠ 0 := fun h => hj ⟨hqp, h⟩
            omega
          · omega
        rw [stringDecomp_mul_pow_eq_zero SD q hge, smul_zero]
    simp_rw [hstep]
    by_cases hqp : SD.len q = p
    · have h0lt : 0 < SD.len q := by omega
      have hplt : p - 1 < SD.len q := by omega
      rw [Finset.sum_eq_single (⟨0, h0lt⟩ : Fin (SD.len q))]
      · rw [dite_eq_left ⟨hqp, rfl⟩]
        symm
        rw [Finset.sum_eq_single (⟨p - 1, hplt⟩ : Fin (SD.len q))]
        · simp [hqp]
        · intro i _ hne
          have hine : (i : ℕ) ≠ p - 1 := fun h => hne (Fin.ext h)
          simp [hine]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hne
        have hjne : (j : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
        exact dite_eq_right (fun hc => hjne hc.2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro i _; simp [hqp]
      · intro j _; exact dite_eq_right (fun hc => hqp hc.1)
  -- Extract cycle conditions on `c0` and `c1`
  have hc0_cyc : ∀ (q : SD.α) (j : Fin (SD.len q)), (j : ℕ) + 1 < SD.len q → c0 ⟨q, j⟩ = 0 := by
    intro q j hj
    have h1 := hmulL (fun idx => c0 idx)
    rw [B.sum_repr a, hLa] at h1
    have h2 := basis_sum_eq_zero_coord B _ h1.symm ⟨q, ⟨(j : ℕ) + 1, hj⟩⟩
    have hpos : 0 < ((⟨(j : ℕ) + 1, hj⟩ : Fin (SD.len q)) : ℕ) := Nat.succ_pos _
    rw [dite_eq_left hpos] at h2
    have hfin : (⟨(⟨(j : ℕ) + 1, hj⟩ : Fin (SD.len q)) - 1, by omega⟩ : Fin (SD.len q)) = j := by
      ext; simp
    rwa [hfin] at h2
  have hc1_cyc : ∀ (q : SD.α), SD.len q = p →
      c1 ⟨q, ⟨0, by have := SD.len_pos q; omega⟩⟩ = 0 := by
    intro q hqp
    have h1 := hmulLp (fun idx => c1 idx)
    rw [B.sum_repr b, hLpb] at h1
    have hplt : p - 1 < SD.len q := by omega
    have h2 := basis_sum_eq_zero_coord B _ h1.symm ⟨q, ⟨p - 1, hplt⟩⟩
    simpa [hqp] using h2
  -- Construct the preimage `y = ofParts y0 y1`
  let d0 : (Σ q : SD.α, Fin (SD.len q)) → K := fun idx =>
    if hj : (idx.2 : ℕ) + 1 < SD.len idx.1 then c1 ⟨idx.1, ⟨(idx.2 : ℕ) + 1, hj⟩⟩ else 0
  let d1 : (Σ q : SD.α, Fin (SD.len q)) → K := fun idx =>
    if hq : SD.len idx.1 = p ∧ (idx.2 : ℕ) = 0 then
      c0 ⟨idx.1, ⟨p - 1, by omega⟩⟩
    else 0
  let y0 : SqZeroAlg K s := ∑ idx, d0 idx • B idx
  let y1 : SqZeroAlg K s := ∑ idx, d1 idx • B idx
  let y : ExtMod K s 1 := fun q => if q.2 = ∅ then y0.coeff q.1 else y1.coeff q.1
  -- Verify `L * y0 = b`
  have hLy0 : L * y0 = b := by
    rw [hmulL d0, ← B.sum_repr b]
    refine Finset.sum_congr rfl fun ⟨q, i⟩ _ => ?_
    congr 1
    by_cases hi : 0 < (i : ℕ)
    · rw [dite_eq_left hi]
      dsimp only [d0]
      have hlt : (i : ℕ) - 1 + 1 < SD.len q := by omega
      rw [dite_eq_left hlt]
      have hfin : (⟨(i : ℕ) - 1 + 1, hlt⟩ : Fin (SD.len q)) = i := by
        ext; dsimp only; omega
      rw [hfin]
    · rw [dite_eq_right hi]
      have hi0 : (i : ℕ) = 0 := by omega
      have hieq : i = ⟨0, by have := SD.len_pos q; omega⟩ := Fin.ext hi0
      rw [hieq]
      symm
      by_cases hqp : SD.len q = p
      · exact hc1_cyc q hqp
      · have hqlt : SD.len q < p := by have := SD.len_le q; omega
        have hrel := SD.deg_rel q hqlt
        apply hc1_wt q ⟨0, by have := SD.len_pos q; omega⟩
        omega
  -- Verify `L^(p - 1) * y1 = a`
  have hLpy1 : L ^ (p - 1) * y1 = a := by
    rw [hmulLp d1, ← B.sum_repr a]
    refine Finset.sum_congr rfl fun ⟨q, i⟩ _ => ?_
    congr 1
    by_cases hqp : SD.len q = p ∧ (i : ℕ) = p - 1
    · rw [dite_eq_left hqp]
      dsimp only [d1]
      rw [dite_eq_left ⟨hqp.1, rfl⟩]
      have hfin : (⟨p - 1, by omega⟩ : Fin (SD.len q)) = i := Fin.ext hqp.2.symm
      rw [hfin]
    · rw [dite_eq_right hqp]
      symm
      by_cases hlt : (i : ℕ) + 1 < SD.len q
      · exact hc0_cyc q i hlt
      · have hitop : (i : ℕ) = SD.len q - 1 := by omega
        have hqlt : SD.len q < p := by
          have hle := SD.len_le q
          by_contra hge
          have hqp' : SD.len q = p := by omega
          exact hqp ⟨hqp', by omega⟩
        have hrel := SD.deg_rel q hqlt
        have hpos := SD.len_pos q
        apply hc0_wt q i
        omega
  -- Verify `y` has weight `h - p` and `D y = x`
  refine ⟨y, ?_, ?_⟩
  · intro T I hne
    rcases fin1_finset_cases I with rfl | rfl
    · simp only [y, ite_true, y0, SqZeroAlg.sum_coeff, SqZeroAlg.smul_coeff]
      refine Finset.sum_eq_zero fun ⟨q, j⟩ _ => ?_
      by_cases hdeg : SD.deg q + (j : ℕ) = T.card
      · dsimp only [d0]
        split_ifs with hj
        · have hne' : 2 * ((SD.deg q + ((j : ℕ) + 1) : ℕ) : ℤ) + ((p : ℤ) - 2) ≠ h := by
            unfold ExtMod.elemWeight at hne
            simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hne
            omega
          rw [hc1_wt q ⟨(j : ℕ) + 1, hj⟩ hne', zero_mul]
        · rw [zero_mul]
      · rw [stringDecomp_basis_isHomog SD q j T (Ne.symm hdeg), mul_zero]
    · have hne_empty : ({0} : Finset (Fin 1)) ≠ ∅ := Finset.singleton_ne_empty 0
      simp only [y, ite_eq_right hne_empty, y1, SqZeroAlg.sum_coeff, SqZeroAlg.smul_coeff]
      refine Finset.sum_eq_zero fun ⟨q, j⟩ _ => ?_
      by_cases hdeg : SD.deg q + (j : ℕ) = T.card
      · dsimp only [d1]
        split_ifs with hq
        · have hne' : 2 * ((SD.deg q + (p - 1) : ℕ) : ℤ) ≠ h := by
            unfold ExtMod.elemWeight at hne
            simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hne
            omega
          rw [hc0_wt q ⟨p - 1, by omega⟩ hne', zero_mul]
        · rw [zero_mul]
      · rw [stringDecomp_basis_isHomog SD q j T (Ne.symm hdeg), mul_zero]
  · ext ⟨T, I⟩
    rcases fin1_finset_cases I with rfl | rfl
    · have hy1_eq : (⟨fun S => y (S, {0})⟩ : SqZeroAlg K s) = y1 := by
        ext S; simp [y]
      rw [(hD_apply y T).1, hy1_eq, hLpy1]
    · have hy0_eq : (⟨fun S => y (S, ∅)⟩ : SqZeroAlg K s) = y0 := by
        ext S; simp [y]
      rw [(hD_apply y T).2, hy0_eq, hLy0]

/-- **Lemma 5** (Calculation in one direction):
    If `v : Fin s → K` has all coordinates nonzero in characteristic `p > 2`, then
    the one-direction Koszul differential `D_L = L ε_1 + L^{p-1} ι_1` on `ExtMod K s 1`
    has vanishing cohomology in all weights `h < s`. -/
theorem lemma5_one_direction {K : Type*} [Field K] {p s : ℕ} [CharP K p]
    (hp : p.Prime) (hp2 : 2 < p)
    (v : Fin s → K) (hv : ∀ a : Fin s, v a ≠ 0)
    (h : ℤ) (hh : h < (s : ℤ)) :
    CohomVanishes p (ExtMod.koszulDiff p (fun (_ : Fin 1) => v) (fun _ => (1 : K))) h := by
  let e := scaleExtEquiv (n := 1) v hv
  refine cohomVanishes_of_conj e
    (fun h' x hx => scaleExt_isWeight (fun a => (v a)⁻¹) hx)
    (fun h' y hy => scaleExt_isWeight v hy)
    ?_ (lemma5_normalized hp hp2 h hh)
  intro x
  change scaleExt (fun a => (v a)⁻¹) (ExtMod.koszulDiff p (fun _ : Fin 1 => v) (fun _ => 1) x) =
    ExtMod.koszulDiff p (fun _ : Fin 1 => fun _ => (1 : K)) (fun _ => 1)
      (scaleExt (fun a => (v a)⁻¹) x)
  rw [ExtMod.koszulDiff_apply, ExtMod.koszulDiff_apply]
  have hlin : scaleAlg (fun a => (v a)⁻¹) (SqZeroAlg.linForm v) =
      SqZeroAlg.linForm (fun _ : Fin s => (1 : K)) := by
    rw [scaleAlg_linForm]
    congr 1; ext a; exact inv_mul_cancel₀ (hv a)
  simp only [Fin.sum_univ_one, one_smul, map_add, scaleExt_mulA, scaleExt_eps, scaleExt_iota,
    scaleAlg_pow, hlin]

end Lemma5

end AdditiveBases
