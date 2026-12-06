import Sqdfsa.QDFA

/-!
# Lower bounds (thesis §3.8)

A QDFA is a DFA on the tuples of its quasi-states (`QDFA.toDFA`). Two words that lead to the
same tuple have the same left quotient, so the number of left quotients of the language, the
size of its minimal DFA, is at most the product of the numbers of reachable quasi-states of the
components (`ncard_range_leftQuotient_le`, theorem `quasidet_lower`). Hence some component has
at least the `k`-th root of this number of reachable quasi-states (`exists_le_pow_ncard_reach`).

The language `Σ* a Σ^(n-1)` (`lastA n`, over `Bool` with `a = true`) has at least `2^n` left
quotients (`two_pow_le_ncard_leftQuotient_lastA`, proposition `lastA_quotients`), so every
`k`-separated QDFA for it has a component with at least `2^(n/k)` reachable quasi-states
(`exists_two_pow_le_lastA`, corollary `quasidet_lower_lastA`).

Not formalized: the matching upper bound for `lastA n` from the automata of the thesis
(proposition `lastA_upper`), and the bound `k 2^(n/k)` on the sum, which follows from the
product bound by the inequality of arithmetic and geometric means.
-/

namespace Sqdfsa

universe u v w

namespace QDFA

variable {α : Type u} {k : ℕ} [NeZero k] {Q : Fin k → Type v} {X : Type w} (M : QDFA α k Q X)

/-- The reachable quasi-states `{δ*(s, w)^i | w ∈ Σ*}` of the `i`-th component. -/
def reach (i : Fin k) : Set (Q i) := Set.range fun w => M.deltaStar M.start w i

theorem toDFA_eval (w : List α) : M.toDFA.eval w = M.deltaStar M.start w := rfl

/-- The left quotient of the language by `w` is determined by the state `δ*(s, w)`. -/
theorem leftQuotient_language (w : List α) :
    M.language.leftQuotient w = M.toDFA.acceptsFrom (M.deltaStar M.start w) := by
  rw [← M.toDFA_accepts, Language.leftQuotient_accepts_apply, toDFA_eval]

/-- Theorem `quasidet_lower`: the number of left quotients of `𝓛_A` is at most
`∏ᵢ |{δ*(s, w)^i | w ∈ Σ*}|`. -/
theorem ncard_range_leftQuotient_le [∀ i, Finite (Q i)] :
    (Set.range M.language.leftQuotient).ncard ≤ ∏ i, Nat.card (M.reach i) := by
  classical
  let f : List α → ∀ i, M.reach i := fun w i => ⟨M.deltaStar M.start w i, w, rfl⟩
  let g : (∀ i, M.reach i) → Language α := fun t => M.toDFA.acceptsFrom fun i => (t i).1
  have hsub : Set.range M.language.leftQuotient ⊆ Set.range g := by
    rintro _ ⟨w, rfl⟩
    exact ⟨f w, (M.leftQuotient_language w).symm⟩
  calc (Set.range M.language.leftQuotient).ncard
      ≤ (Set.range g).ncard := Set.ncard_le_ncard hsub (Set.finite_range g)
    _ = (g '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (∀ i, M.reach i)).ncard := Set.ncard_image_le Set.finite_univ
    _ = Nat.card (∀ i, M.reach i) := Set.ncard_univ _
    _ = ∏ i, Nat.card (M.reach i) := Nat.card_pi

/-- The left quotients of the language of a QDFA with finite components form a finite set. -/
theorem finite_range_leftQuotient [∀ i, Finite (Q i)] :
    (Set.range M.language.leftQuotient).Finite := by
  refine (Set.finite_range fun q : ∀ i, Q i => M.toDFA.acceptsFrom q).subset ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨_, (M.leftQuotient_language w).symm⟩

/-- Some component has at least the `k`-th root of the number of left quotients as reachable
quasi-states. -/
theorem exists_le_pow_ncard_reach [∀ i, Finite (Q i)] :
    ∃ i, (Set.range M.language.leftQuotient).ncard ≤ Nat.card (M.reach i) ^ k := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => Nat.card (M.reach i))
    ⟨0, Finset.mem_univ _⟩
  refine ⟨i, M.ncard_range_leftQuotient_le.trans ?_⟩
  calc ∏ j, Nat.card (M.reach j) ≤ Nat.card (M.reach i) ^ (Finset.univ : Finset (Fin k)).card :=
        Finset.prod_le_pow_card _ _ _ fun j hj => hi j hj
    _ = Nat.card (M.reach i) ^ k := by rw [Finset.card_univ, Fintype.card_fin]

end QDFA

/-! ### The language `Σ* a Σ^(n-1)` -/

/-- `Σ* a Σ^(n-1)` over `Σ = Bool` with `a = true`: the `n`-th symbol from the end is `true`. -/
def lastA (n : ℕ) : Language Bool := {w | ∃ u v, w = u ++ true :: v ∧ v.length + 1 = n}

/-- If `f j = true`, then `f · false^j ∈ Σ* a Σ^(n-1)`. -/
theorem ofFn_append_mem_lastA {n : ℕ} (f : Fin n → Bool) (j : Fin n) (hj : f j = true) :
    List.ofFn f ++ List.replicate j false ∈ lastA n := by
  have hlen : j.1 < (List.ofFn f).length := by simp
  refine ⟨(List.ofFn f).take j, (List.ofFn f).drop (j + 1) ++ List.replicate j false, ?_, ?_⟩
  · have h := List.drop_eq_getElem_cons hlen
    rw [List.getElem_ofFn, hj] at h
    rw [← List.cons_append, ← h, ← List.append_assoc, List.take_append_drop]
  · simp only [List.length_append, List.length_drop, List.length_ofFn, List.length_replicate]
    omega

/-- If `f j = false`, then `f · false^j ∉ Σ* a Σ^(n-1)`. -/
theorem ofFn_append_not_mem_lastA {n : ℕ} (f : Fin n → Bool) (j : Fin n) (hj : f j = false) :
    List.ofFn f ++ List.replicate j false ∉ lastA n := by
  rintro ⟨u, v, h, hv⟩
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_ofFn, List.length_replicate, List.length_cons] at hl
  have hu : u.length = j := by omega
  have h' : (List.ofFn f ++ List.replicate j false)[j.1]? = (u ++ true :: v)[j.1]? := by rw [h]
  rw [List.getElem?_append_left (by simp), List.getElem?_ofFn, ← hu,
    List.getElem?_append_right le_rfl, Nat.sub_self] at h'
  simp only [List.getElem?_cons_zero] at h'
  simp at h'
  obtain ⟨_, h''⟩ := h'
  rw [show (⟨u.length, _⟩ : Fin n) = j from Fin.ext hu, hj] at h''
  exact Bool.false_ne_true h''

/-- The left quotients `w⁻¹ L` for the `2^n` words `w` of length `n` are pairwise different. -/
theorem leftQuotient_ofFn_injective (n : ℕ) :
    Function.Injective fun f : Fin n → Bool => (lastA n).leftQuotient (List.ofFn f) := by
  intro f g hfg
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hmem := congrArg (List.replicate j.1 false ∈ ·) hfg
  simp only [Language.mem_leftQuotient] at hmem
  cases hf : f j <;> cases hg : g j <;> simp_all [ofFn_append_mem_lastA,
    ofFn_append_not_mem_lastA]

/-- Proposition `lastA_quotients`: `Σ* a Σ^(n-1)` has at least `2^n` left quotients, provided
they form a finite set. -/
theorem two_pow_le_ncard_leftQuotient_lastA {n : ℕ}
    (hfin : (Set.range (lastA n).leftQuotient).Finite) :
    2 ^ n ≤ (Set.range (lastA n).leftQuotient).ncard := by
  have hsub : Set.range (fun f : Fin n → Bool => (lastA n).leftQuotient (List.ofFn f)) ⊆
      Set.range (lastA n).leftQuotient := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, rfl⟩
  calc 2 ^ n = Nat.card (Fin n → Bool) := by simp
    _ = (Set.range fun f : Fin n → Bool => (lastA n).leftQuotient (List.ofFn f)).ncard :=
        (Set.ncard_range_of_injective (leftQuotient_ofFn_injective n)).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

/-- Corollary `quasidet_lower_lastA`: every `k`-separated QDFA for `Σ* a Σ^(n-1)` has
`∏ᵢ |{δ*(s, w)^i}| ≥ 2^n` and a component with `|{δ*(s, w)^i}|^k ≥ 2^n`. -/
theorem two_pow_le_prod_lastA {k : ℕ} [NeZero k] {Q : Fin k → Type v} {X : Type w} [∀ i, Finite (Q i)]
    {n : ℕ} (M : QDFA Bool k Q X) (hM : M.language = lastA n) :
    2 ^ n ≤ ∏ i, Nat.card (M.reach i) := by
  have hfin := M.finite_range_leftQuotient
  have hle := M.ncard_range_leftQuotient_le
  rw [hM] at hfin hle
  exact (two_pow_le_ncard_leftQuotient_lastA hfin).trans hle

theorem exists_two_pow_le_lastA {k : ℕ} [NeZero k] {Q : Fin k → Type v} {X : Type w}
    [∀ i, Finite (Q i)] {n : ℕ} (M : QDFA Bool k Q X) (hM : M.language = lastA n) :
    ∃ i, 2 ^ n ≤ Nat.card (M.reach i) ^ k := by
  have hfin := M.finite_range_leftQuotient
  obtain ⟨i, hi⟩ := M.exists_le_pow_ncard_reach
  rw [hM] at hfin hi
  exact ⟨i, (two_pow_le_ncard_leftQuotient_lastA hfin).trans hi⟩

end Sqdfsa
