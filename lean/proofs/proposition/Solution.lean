import Target

open Matroid Set

/-! A rank-two counterexample to Aliabadi–Zerbib, Question 2.12, over the integers with their
usual order.

* `M` has ground set `-3, -1, 1`. Its elements `-3` and `1` are parallel and `-1` is a coloop,
  so its bases are `{-3, -1}` and `{-1, 1}`.
* `N` has ground set `-2, -1, 1`. Its elements `-1` and `1` are parallel and `-2` is a coloop,
  so its bases are `{-2, -1}` and `{-2, 1}`. Every singleton is independent, so `N` is paving.
* Both ground sets have three elements, one more than the common rank two, and both contain
  positive and negative integers. The largest element `1` of `E(M)` is not a sum `a + b` with
  `a ∈ E(M)` and `b ∈ E(N)`. Every nonzero subgroup of `ℤ` is infinite.
* For the ordered basis `(-1, 1)` of `M`, the conditions `-1 + b₁ ∉ E(M)` and `1 + b₂ ∉ E(M)`
  force `b₁` and `b₂` into the parallel class `{-1, 1}` of `N`. So two distinct such elements
  never form a basis of `N`.

Both matroids are pulled back from the free matroid on the two labels `0` and `1`. -/

/-- The ground set of `M`. -/
def AZ.groundM : Set ℤ := ↑({-3, -1, 1} : Finset ℤ)

/-- The ground set of `N`. -/
def AZ.groundN : Set ℤ := ↑({-2, -1, 1} : Finset ℤ)

/-- Label 1 marks the coloop `-1` of `M`; every other integer gets label 0. -/
def AZ.labelM (x : ℤ) : ℤ := if x = -1 then 1 else 0

/-- Label 1 marks the coloop `-2` of `N`; every other integer gets label 0. -/
def AZ.labelN (x : ℤ) : ℤ := if x = -2 then 1 else 0

/-- The labels. -/
def AZ.labels : Set ℤ := {0, 1}

/-- The source matroid. -/
noncomputable def AZ.M : Matroid ℤ := (freeOn AZ.labels).comapOn AZ.groundM AZ.labelM

/-- The target matroid. -/
noncomputable def AZ.N : Matroid ℤ := (freeOn AZ.labels).comapOn AZ.groundN AZ.labelN

theorem AZ.mem_groundM (x : ℤ) : x ∈ AZ.groundM ↔ x = -3 ∨ x = -1 ∨ x = 1 := by
  simp [AZ.groundM]

theorem AZ.mem_groundN (x : ℤ) : x ∈ AZ.groundN ↔ x = -2 ∨ x = -1 ∨ x = 1 := by
  simp [AZ.groundN]

theorem AZ.labelM_mem (x : ℤ) : AZ.labelM x ∈ AZ.labels := by
  unfold AZ.labelM AZ.labels
  split_ifs <;> simp

theorem AZ.labelN_mem (x : ℤ) : AZ.labelN x ∈ AZ.labels := by
  unfold AZ.labelN AZ.labels
  split_ifs <;> simp

theorem AZ.M_indep_iff (I : Set ℤ) :
    AZ.M.Indep I ↔ InjOn AZ.labelM I ∧ I ⊆ AZ.groundM := by
  rw [AZ.M, comapOn_indep_iff, freeOn_indep_iff]
  exact and_iff_right (image_subset_iff.2 fun x _ => AZ.labelM_mem x)

theorem AZ.N_indep_iff (I : Set ℤ) :
    AZ.N.Indep I ↔ InjOn AZ.labelN I ∧ I ⊆ AZ.groundN := by
  rw [AZ.N, comapOn_indep_iff, freeOn_indep_iff]
  exact and_iff_right (image_subset_iff.2 fun x _ => AZ.labelN_mem x)

theorem AZ.M_isBase_iff (B : Set ℤ) :
    AZ.M.IsBase B ↔ AZ.labelM '' B = AZ.labels ∧ InjOn AZ.labelM B ∧ B ⊆ AZ.groundM := by
  have hs : SurjOn AZ.labelM AZ.groundM (freeOn AZ.labels).E := by
    intro y hy
    simp only [freeOn_ground, AZ.labels, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨1, (AZ.mem_groundM 1).2 (by norm_num), by decide⟩
    · exact ⟨-1, (AZ.mem_groundM (-1)).2 (by norm_num), by decide⟩
  rw [AZ.M, comapOn_isBase_iff_of_surjOn hs, freeOn_isBase_iff]

theorem AZ.N_isBase_iff (B : Set ℤ) :
    AZ.N.IsBase B ↔ AZ.labelN '' B = AZ.labels ∧ InjOn AZ.labelN B ∧ B ⊆ AZ.groundN := by
  have hs : SurjOn AZ.labelN AZ.groundN (freeOn AZ.labels).E := by
    intro y hy
    simp only [freeOn_ground, AZ.labels, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨-1, (AZ.mem_groundN (-1)).2 (by norm_num), by decide⟩
    · exact ⟨-2, (AZ.mem_groundN (-2)).2 (by norm_num), by decide⟩
  rw [AZ.N, comapOn_isBase_iff_of_surjOn hs, freeOn_isBase_iff]

/-- Injectivity on a pair with distinct labels. -/
theorem AZ.injOn_pair (f : ℤ → ℤ) (u v : ℤ) (h : f u ≠ f v) : InjOn f {u, v} := by
  intro x hx y hy hxy
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

theorem AZ.M_base : AZ.M.IsBase {-1, 1} := by
  rw [AZ.M_isBase_iff]
  refine ⟨?_, AZ.injOn_pair _ _ _ (by decide), ?_⟩
  · rw [image_pair]
    have h1 : AZ.labelM (-1) = 1 := by decide
    have h2 : AZ.labelM 1 = 0 := by decide
    rw [h1, h2, AZ.labels, pair_comm]
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rw [AZ.mem_groundM]
    omega

theorem AZ.N_base : AZ.N.IsBase {-2, -1} := by
  rw [AZ.N_isBase_iff]
  refine ⟨?_, AZ.injOn_pair _ _ _ (by decide), ?_⟩
  · rw [image_pair]
    have h1 : AZ.labelN (-2) = 1 := by decide
    have h2 : AZ.labelN (-1) = 0 := by decide
    rw [h1, h2, AZ.labels, pair_comm]
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rw [AZ.mem_groundN]
    omega

theorem AZ.M_eRank : AZ.M.eRank = 2 := by
  rw [← AZ.M_base.encard_eq_eRank]
  exact encard_pair (by decide)

theorem AZ.N_eRank : AZ.N.eRank = 2 := by
  rw [← AZ.N_base.encard_eq_eRank]
  exact encard_pair (by decide)

theorem AZ.groundM_encard : AZ.groundM.encard = 3 := by
  rw [AZ.groundM, encard_coe_eq_coe_finsetCard]
  rfl

theorem AZ.groundN_encard : AZ.groundN.encard = 3 := by
  rw [AZ.groundN, encard_coe_eq_coe_finsetCard]
  rfl

/-- A finite set whose extended cardinality plus one is two is a singleton. -/
theorem AZ.singleton_of_encard (X : Set ℤ) (hfin : X.Finite) (h : X.encard + 1 = 2) :
    ∃ x, X = {x} := by
  rw [← hfin.cast_ncard_eq] at h
  have h1 : X.ncard = 1 := by
    have h' : ((X.ncard + 1 : ℕ) : ℕ∞) = ((2 : ℕ) : ℕ∞) := by
      push_cast
      exact h
    have h'' : X.ncard + 1 = 2 := by exact_mod_cast h'
    omega
  exact ncard_eq_one.1 h1

/-- Every nonzero subgroup of the integers is infinite. -/
theorem AZ.subgroup_infinite (H : AddSubgroup ℤ) (hH : H ≠ ⊥) : (H : Set ℤ).Infinite := by
  obtain ⟨⟨h, hmem⟩, hne⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero).1 hH
  have hh : h ≠ 0 := fun e => hne (Subtype.ext e)
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ => n * h) ?_ ?_
  · intro m n hmn
    exact mul_right_cancel₀ hh hmn
  · intro n
    have hz := H.zsmul_mem hmem n
    rwa [zsmul_eq_mul, Int.cast_id] at hz

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hMfin : AZ.groundM.Finite := Finset.finite_toSet _
  have hNfin : AZ.groundN.Finite := Finset.finite_toSet _
  have hMloop : AZ.M.Loopless := loopless_iff_forall_isNonloop.2 fun e he =>
    indep_singleton.1 ((AZ.M_indep_iff _).2 ⟨injOn_singleton _ _, singleton_subset_iff.2 he⟩)
  have hNloop : AZ.N.Loopless := loopless_iff_forall_isNonloop.2 fun e he =>
    indep_singleton.1 ((AZ.N_indep_iff _).2 ⟨injOn_singleton _ _, singleton_subset_iff.2 he⟩)
  have hsubgroup : ∀ H : AddSubgroup ℤ, H ≠ ⊥ → AZ.M.E.encard < (H : Set ℤ).encard := by
    intro H hH
    rw [(AZ.subgroup_infinite H hH).encard_eq, encard_lt_top_iff]
    exact hMfin
  have hpav : ∀ X ⊆ AZ.N.E, X.encard + 1 = AZ.N.eRank → AZ.N.Indep X := by
    intro X hX hc
    rw [AZ.N_eRank] at hc
    obtain ⟨x, rfl⟩ := AZ.singleton_of_encard X (hNfin.subset hX) hc
    exact (AZ.N_indep_iff _).2 ⟨injOn_singleton _ _, hX⟩
  have hnotS : (1 : ℤ) ∉ {z : ℤ | ∃ a ∈ AZ.M.E, ∃ b ∈ AZ.N.E, z = a + b} := by
    rintro ⟨a, ha, b, hb, hab⟩
    have ha' := (AZ.mem_groundM a).1 ha
    have hb' := (AZ.mem_groundN b).1 hb
    omega
  have key := h ℤ AZ.M AZ.N ⟨hMfin⟩ ⟨hNfin⟩ hMloop hNloop
    (by rw [AZ.M_eRank]; norm_num) (by rw [AZ.M_eRank, AZ.N_eRank])
    (by rw [AZ.M_eRank]; exact AZ.groundM_encard)
    (by rw [AZ.M_eRank]; exact AZ.groundN_encard)
    hsubgroup hpav (fun x y : ℤ => x ≤ y)
    (fun a _ => le_refl a)
    (fun a _ b _ h1 h2 => le_antisymm h1 h2)
    (fun a _ b _ c _ h1 h2 => le_trans h1 h2)
    (fun a _ b _ => le_total a b)
    (fun a _ b _ c _ _ _ hab => Int.add_le_add_right hab c)
    ⟨1, (AZ.mem_groundM 1).2 (by norm_num), by norm_num, by norm_num⟩
    ⟨-1, (AZ.mem_groundM (-1)).2 (by norm_num), by norm_num, by norm_num⟩
    ⟨1, (AZ.mem_groundN 1).2 (by norm_num), by norm_num, by norm_num⟩
    ⟨-1, (AZ.mem_groundN (-1)).2 (by norm_num), by norm_num, by norm_num⟩
    ⟨1, (AZ.mem_groundM 1).2 (by norm_num),
      fun a ha => by have ha' := (AZ.mem_groundM a).1 ha; omega, hnotS⟩
  have hinj : Function.Injective ![(-1 : ℤ), 1] := by decide
  have hrange : Set.range ![(-1 : ℤ), 1] = {-1, 1} := by
    ext x
    simp only [mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
  have hbaseM : AZ.M.IsBase (Set.range ![(-1 : ℤ), 1]) := by
    rw [hrange]
    exact AZ.M_base
  obtain ⟨b, hbinj, hbase, hsum⟩ := key 2 ![(-1 : ℤ), 1] hinj hbaseM
  obtain ⟨-, hinjOn, hsub⟩ := (AZ.N_isBase_iff _).1 hbase
  have hb0 := (AZ.mem_groundN (b 0)).1 (hsub (mem_range_self 0))
  have hb1 := (AZ.mem_groundN (b 1)).1 (hsub (mem_range_self 1))
  have hs0 : ¬ ((-1 : ℤ) + b 0 = -3 ∨ (-1 : ℤ) + b 0 = -1 ∨ (-1 : ℤ) + b 0 = 1) :=
    fun hc => hsum 0 ((AZ.mem_groundM _).2 hc)
  have hs1 : ¬ ((1 : ℤ) + b 1 = -3 ∨ (1 : ℤ) + b 1 = -1 ∨ (1 : ℤ) + b 1 = 1) :=
    fun hc => hsum 1 ((AZ.mem_groundM _).2 hc)
  have hl0 : AZ.labelN (b 0) = 0 := by
    unfold AZ.labelN
    split_ifs with hc
    · omega
    · rfl
  have hl1 : AZ.labelN (b 1) = 0 := by
    unfold AZ.labelN
    split_ifs with hc
    · omega
    · rfl
  have heq := hinjOn (mem_range_self 0) (mem_range_self 1) (hl0.trans hl1.symm)
  exact absurd (hbinj heq) (by decide)
