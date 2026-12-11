import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (G : Type) [AddCommGroup G] (M N : Matroid G),
    M.Finite →
    N.Finite →
    M.Loopless →
    N.Loopless →
    0 < M.eRank →
    M.eRank = N.eRank →
    M.E.encard = M.eRank + 1 →
    N.E.encard = M.eRank + 1 →
    (∀ H : AddSubgroup G, H ≠ ⊥ → M.E.encard < (H : Set G).encard) →
    (∀ X ⊆ N.E, X.encard + 1 = N.eRank → N.Indep X) →
    let S : Set G := {z | ∃ a ∈ M.E, ∃ b ∈ N.E, z = a + b}
    let D : Set G := M.E ∪ N.E ∪ S ∪ {(0 : G)}
    ∀ (le : G → G → Prop),
      (∀ a ∈ D, le a a) →
      (∀ a ∈ D, ∀ b ∈ D, le a b → le b a → a = b) →
      (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, le a b → le b c → le a c) →
      (∀ a ∈ D, ∀ b ∈ D, le a b ∨ le b a) →
      (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
        a + c ∈ D → b + c ∈ D → le a b → le (a + c) (b + c)) →
      (∃ a ∈ M.E, le 0 a ∧ a ≠ 0) →
      (∃ a ∈ M.E, le a 0 ∧ a ≠ 0) →
      (∃ b ∈ N.E, le 0 b ∧ b ≠ 0) →
      (∃ b ∈ N.E, le b 0 ∧ b ≠ 0) →
      (∃ x ∈ M.E, (∀ a ∈ M.E, le a x) ∧ x ∉ S) →
      ∀ (k : ℕ) (a : Fin k → G), Function.Injective a → M.IsBase (Set.range a) →
        ∃ b : Fin k → G, Function.Injective b ∧ N.IsBase (Set.range b) ∧
          ∀ i, a i + b i ∉ M.E
