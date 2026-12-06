import Sqdfsa.Boundary
import Sqdfsa.LowerBound

/-!
# Quasi-determinization with parts (thesis §3.7)

The quasi-states of `𝒜ᵇ` are the projections `Reach(w) ∩ B_i` onto the bags. A state matters for
the future of `Reach(w)` only if it is *active* (`active`): if it has a transition labelled with a
symbol, or if it is final. Moreover, a boundary state belongs to several bags, so its membership
in `Reach(w)` is recorded several times.

Parts `P_1, …, P_k` (`IsParts`) are sets with

* `Q_i ∩ Q^act ⊆ P_i ⊆ B_i`,
* `Q^act ⊆ P_1 ∪ … ∪ P_k`,
* if a separator state `x` has a transition labelled with a symbol into `Q_i`, then `x ∈ P_i`.

The construction `𝒜ᵖ` (`partsDet`) is `𝒜ᵇ` with the bags replaced by the parts in the start
state and in `η_i`. The bags are parts (`isParts_bag`, `partsDet_bag`), so `𝒜ᵇ` is a special
case.

Results:
* `deltaStar_partsDet`: Lemma `parts_invariant`, `δ*(s, w)^i = Reach(w) ∩ P_i`, and
  `partsDet_language`: `𝒜ᵖ` recognizes `𝓛_A`.
* `natCard_reach_partsDet_le`: every component of `𝒜ᵖ` has at most as many reachable
  quasi-states as the same component of `𝒜ᵇ`.
* `ncard_partsClosure_le`, `ncard_partsTauImage_le`, `ncard_partsClosure_le_kernels`,
  `ncard_partsTauImage_le_kernels`: Lemma `parts_size`, the explored quasi-states `Uᵖ_i` and the
  rows `Tᵖ_i` number at most `2^{|P_i|}` and at most `2^{m_i + |X_i|}`.
* `partsCost_le`, `partsCost_le_kernels`: Theorem `quasidet_parts`, the construction takes
  `O(Σᵢ (|Σ| + 2^{|X_i|})·|Q|·2^{|P_i|})` and `O(Σᵢ (|Σ| + 2^{|X_i|})·|Q|·2^{m_i + |X_i|})`
  time.
* `ownerParts_isParts`, `sum_ncard_ownerParts`: Proposition `owner_parts`, an assignment of the
  active separator states to components whose symbol transitions they feed gives pairwise disjoint
  parts with `Σᵢ |P_i| = |Q^act|`; `eq_of_mem_disjoint_parts` is the converse.
-/

set_option linter.unusedSectionVars false

open scoped Function

namespace Sqdfsa

namespace FSA

variable {α Q : Type*} {k : ℕ} [NeZero k] {A : FSA α Q} {part : Q → Option (Fin k)}
  {bnd : Fin k → Set Q} {P : Fin k → Set Q}

variable (A) in
/-- The active states `Q^act`: the final states and the states with a transition labelled with a
symbol. -/
def active : Set Q := A.final ∪ {p | ∃ a q, (p, some a, q) ∈ A.delta}

theorem mem_active_of_delta {p q : Q} {a : α} (h : (p, some a, q) ∈ A.delta) : p ∈ A.active :=
  Or.inr ⟨a, q, h⟩

/-- `Δ̂_f(P, {σ})` depends only on the active states of `P`. -/
theorem stepSet_inter_active (T : Set Q) (a : α) : A.stepSet (T ∩ A.active) a = A.stepSet T a := by
  ext q
  constructor
  · rintro ⟨p, hp, h⟩; exact ⟨p, hp.1, h⟩
  · rintro ⟨p, hp, h⟩; exact ⟨p, ⟨hp, mem_active_of_delta h⟩, h⟩

variable (A part bnd) in
/-- `P_1, …, P_k` are parts for the boundaries `X_1, …, X_k`. -/
structure IsParts (P : Fin k → Set Q) : Prop where
  /-- `P_i ⊆ B_i`. -/
  subset_bag : ∀ i, P i ⊆ bag part bnd i
  /-- `Q_i ∩ Q^act ⊆ P_i`. -/
  interior : ∀ i, {q | part q = some i} ∩ A.active ⊆ P i
  /-- The parts cover the active states. -/
  cover : ∀ q ∈ A.active, ∃ i, q ∈ P i
  /-- A separator state with a transition labelled with a symbol into `Q_i` belongs to `P_i`. -/
  feed : ∀ {x q : Q} {a : α} {i : Fin k}, part x = none → (x, some a, q) ∈ A.delta →
    part q = some i → x ∈ P i

theorem IsParts.subset_comp (hP : A.IsParts part bnd P) (i : Fin k) : P i ⊆ comp part i :=
  (hP.subset_bag i).trans (bag_subset_comp i)

/-- The bags are parts. -/
theorem isParts_bag (hB : A.IsBoundary part bnd) : A.IsParts part bnd (bag part bnd) where
  subset_bag _ := le_rfl
  interior _ _ h := Or.inl h.1
  cover q _ := by
    rcases h : part q with _ | i
    · obtain ⟨i, hi⟩ := hB.cover q h
      exact ⟨i, Or.inr ⟨hi, h⟩⟩
    · exact ⟨i, Or.inl h⟩
  feed {_ _ _ i} _ hd hq := (hB.adj i hd (Or.inr hq)).1

/-- The source of a transition labelled with a symbol into `Q_i` belongs to `P_i`. -/
theorem IsParts.mem_of_delta (hB : A.IsBoundary part bnd) (hP : A.IsParts part bnd P)
    {y z : Q} {a : α} {i : Fin k} (h : (y, some a, z) ∈ A.delta) (hz : part z = some i) :
    y ∈ P i := by
  rcases (hB.adj i h (Or.inr hz)).1 with hy | ⟨-, hy⟩
  · exact hP.interior i ⟨hy, mem_active_of_delta h⟩
  · exact hP.feed hy h hz

variable (A part bnd P) in
/-- The quasi-determinization with parts `𝒜ᵖ`. -/
def partsDet (hP : ∀ i, P i ⊆ comp part i) : QDFA α k (QuasiState part) (SepState part) where
  start i := ⟨A.eclose A.start ∩ P i, Set.inter_subset_right.trans (hP i)⟩
  final _ := {T | (T.1 ∩ A.final).Nonempty}
  tau := (A.quasiDet part).tau
  rho := (A.quasiDet part).rho
  eta i T E := ⟨(T.1 ∩ P i) ∪ (A.eclose (E.1 ∩ bnd i) ∩ P i),
    Set.union_subset (Set.inter_subset_right.trans (hP i))
      (Set.inter_subset_right.trans (hP i))⟩
  etaX := (A.quasiDet part).etaX

/-- `𝒜ᵇ` is `𝒜ᵖ` for the bags. -/
theorem partsDet_bag :
    A.partsDet part bnd (bag part bnd) bag_subset_comp = A.boundaryDet part bnd := rfl

section Invariant

variable (hB : A.IsBoundary part bnd) (hP : A.IsParts part bnd P)
include hB hP

theorem mem_deltaX_partsDet (q : ∀ i, QuasiState part i) (a : α) (x : Q) :
    x ∈ ((A.partsDet part bnd P hP.subset_comp).deltaX q a).1 ↔
      ∃ r, x ∈ A.compClose part r (A.stepSet (q r).1 a) ∧ x ∈ sepX part :=
  mem_iterEtaX _ Subtype.val (fun _ _ => rfl) _ x

/-- The separator state after a step is `Reach(w σ) ∩ X`. -/
theorem deltaX_partsDet_reach (w : List α) (a : α) (q : ∀ i, QuasiState part i)
    (hq : ∀ i, (q i).1 = A.reach w ∩ P i) (x : Q) :
    x ∈ ((A.partsDet part bnd P hP.subset_comp).deltaX q a).1 ↔
      x ∈ A.reach (w ++ [a]) ∧ x ∈ sepX part := by
  rw [mem_deltaX_partsDet hB hP]
  constructor
  · rintro ⟨r, ⟨-, p, ⟨y, hy, hyp⟩, hpx⟩, hx⟩
    rw [hq] at hy
    obtain ⟨s, hs, hsy⟩ := hy.1
    exact ⟨⟨s, hs, Star.snoc_iff.mpr ⟨y, p, hsy, hyp, hpx⟩⟩, hx⟩
  · rintro ⟨⟨s, hs, hsx⟩, hx⟩
    obtain ⟨y, z, hsy, hyz, hzx⟩ := Star.snoc_iff.mp hsx
    obtain ⟨r, hr⟩ := hP.cover y (mem_active_of_delta hyz)
    refine ⟨r, ⟨sepX_subset_comp r hx, z, ⟨y, ?_, hyz⟩, hzx⟩, hx⟩
    rw [hq]; exact ⟨⟨s, hs, hsy⟩, hr⟩

/-- One step of Lemma `parts_invariant`. -/
theorem delta_partsDet_reach (w : List α) (a : α) (q : ∀ i, QuasiState part i)
    (hq : ∀ i, (q i).1 = A.reach w ∩ P i) (i : Fin k) :
    ((A.partsDet part bnd P hP.subset_comp).delta q a i).1 = A.reach (w ++ [a]) ∩ P i := by
  have hX := deltaX_partsDet_reach hB hP w a q hq
  show (A.compClose part i (A.stepSet (q i).1 a) ∩ P i) ∪
      (A.eclose (((A.partsDet part bnd P hP.subset_comp).deltaX q a).1 ∩ bnd i) ∩ P i) = _
  ext x
  simp only [Set.mem_union, Set.mem_inter_iff]
  constructor
  · rintro (⟨⟨-, p, ⟨y, hy, hyp⟩, hpx⟩, hx⟩ | ⟨⟨e, ⟨he, -⟩, hex⟩, hx⟩)
    · rw [hq] at hy
      obtain ⟨s, hs, hsy⟩ := hy.1
      exact ⟨⟨s, hs, Star.snoc_iff.mpr ⟨y, p, hsy, hyp, hpx⟩⟩, hx⟩
    · obtain ⟨⟨s, hs, hse⟩, -⟩ := (hX e).mp he
      exact ⟨⟨s, hs, by simpa using hse.trans hex⟩, hx⟩
  · rintro ⟨⟨s, hs, hsx⟩, hx⟩
    obtain ⟨y, z, hsy, hyz, hzx⟩ := Star.snoc_iff.mp hsx
    by_cases hyi : y ∈ P i
    · refine Or.inl ⟨⟨hP.subset_comp i hx, z, ⟨y, ?_, hyz⟩, hzx⟩, hx⟩
      rw [hq]; exact ⟨⟨s, hs, hsy⟩, hyi⟩
    · have hxR : x ∈ A.reach (w ++ [a]) := ⟨s, hs, hsx⟩
      rcases hP.subset_bag i hx with hxi | hxb
      · -- `x ∈ Q_i`: the `σ`-transition does not enter `Q_i`, so the `ε`-run from `z` enters
        -- `Q_i` through `X_i`
        have hz : part z ≠ some i := fun hz => hyi (hP.mem_of_delta hB hyz hz)
        obtain ⟨e, he, w₁, w₂, hw, hze, hex⟩ := hB.exists_bnd_of_star hzx hz hxi
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hw.symm
        have heR : e ∈ A.reach (w ++ [a]) :=
          ⟨s, hs, Star.snoc_iff.mpr ⟨y, z, hsy, hyz, hze⟩⟩
        exact Or.inr ⟨⟨e, ⟨(hX e).mpr ⟨heR, he.2⟩, he.1⟩, hex⟩, hx⟩
      · -- `x ∈ X_i`: it is part of the separator state
        exact Or.inr ⟨⟨x, ⟨(hX x).mpr ⟨hxR, hxb.2⟩, hxb.1⟩, Star.refl x⟩, hx⟩

/-- Lemma `parts_invariant`: `δ*(s, w)^i = Reach(w) ∩ P_i`. -/
theorem deltaStar_partsDet (w : List α) (i : Fin k) :
    ((A.partsDet part bnd P hP.subset_comp).deltaStar
      (A.partsDet part bnd P hP.subset_comp).start w i).1 = A.reach w ∩ P i := by
  induction w using List.reverseRecOn generalizing i with
  | nil => rfl
  | append_singleton w a ih =>
    rw [QDFA.deltaStar_append_singleton]
    exact delta_partsDet_reach hB hP w a _ ih i

/-- `𝒜ᵖ` recognizes the language of `A`. -/
theorem partsDet_language : (A.partsDet part bnd P hP.subset_comp).language = A.language := by
  ext w
  show (∃ i, (((A.partsDet part bnd P hP.subset_comp).deltaStar
    (A.partsDet part bnd P hP.subset_comp).start w i).1 ∩ A.final).Nonempty) ↔ w ∈ A.language
  simp only [deltaStar_partsDet hB hP]
  constructor
  · rintro ⟨i, f, ⟨⟨s, hs, hsf⟩, -⟩, hf⟩
    exact ⟨s, hs, f, hf, hsf⟩
  · rintro ⟨s, hs, f, hf, hsf⟩
    obtain ⟨i, hi⟩ := hP.cover f (Or.inl hf)
    exact ⟨i, f, ⟨⟨s, hs, hsf⟩, hi⟩, hf⟩

/-- The reachable quasi-states of `𝒜ᵖ` are the restrictions of those of `𝒜ᵇ` to the parts. -/
theorem reach_partsDet_subset (i : Fin k) :
    Subtype.val '' (A.partsDet part bnd P hP.subset_comp).reach i ⊆
      (· ∩ P i) '' (Subtype.val '' (A.boundaryDet part bnd).reach i) := by
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, ⟨w, rfl⟩, rfl⟩, ?_⟩
  simp only [deltaStar_partsDet hB hP, deltaStar_boundaryDet hB, Set.inter_assoc,
    Set.inter_eq_right.mpr (hP.subset_bag i)]

/-- Every component of `𝒜ᵖ` has at most as many reachable quasi-states as the same component of
`𝒜ᵇ`. -/
theorem natCard_reach_partsDet_le [Finite Q] (i : Fin k) :
    Nat.card ((A.partsDet part bnd P hP.subset_comp).reach i) ≤
      Nat.card ((A.boundaryDet part bnd).reach i) := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ← Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_image_of_injective ((A.boundaryDet part bnd).reach i) Subtype.val_injective]
  exact (Set.ncard_le_ncard (reach_partsDet_subset hB hP i) (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))

end Invariant

/-! ### The per-component construction -/

section Size

variable (hP : ∀ i, P i ⊆ comp part i)

variable (A part bnd P) in
/-- One step of the exploration of component `i`: `T ↦ ηᵖ_i(τ_i(T, σ), x)`. -/
def partsStep (i : Fin k) (T : QuasiState part i) (b : α × SepState part) : QuasiState part i :=
  (A.partsDet part bnd P hP).eta i ((A.partsDet part bnd P hP).tau i T b.1) b.2

variable (A part bnd P) in
/-- `Uᵖ_i`: the quasi-states explored by the per-component construction with parts. -/
def partsClosure (i : Fin k) : Set (QuasiState part i) :=
  reachable (A.partsStep part bnd P hP i) ((A.partsDet part bnd P hP).start i)

variable (A part bnd P) in
/-- `Tᵖ_i`: the distinct values `τ_i(T, σ) ∩ P_i` for `T ∈ Uᵖ_i`, the rows of the table of
`ηᵖ_i`. -/
def partsTauImage (i : Fin k) : Set (Set Q) :=
  {t | ∃ T ∈ A.partsClosure part bnd P hP i, ∃ a,
    t = ((A.partsDet part bnd P hP).tau i T a).1 ∩ P i}

/-- Every reachable global state has its `i`-th component in `Uᵖ_i`. -/
theorem deltaStar_mem_partsClosure (w : List α) (i : Fin k) :
    (A.partsDet part bnd P hP).deltaStar (A.partsDet part bnd P hP).start w i ∈
      A.partsClosure part bnd P hP i := by
  induction w using List.reverseRecOn with
  | nil => exact start_mem_reachable
  | append_singleton w a ih =>
    rw [QDFA.deltaStar_append_singleton]
    exact mem_reachable_step ih (a, (A.partsDet part bnd P hP).deltaX _ a)

theorem partsClosure_subset_powerset (i : Fin k) :
    Subtype.val '' A.partsClosure part bnd P hP i ⊆ 𝒫 (P i) := by
  rintro _ ⟨T, hT, rfl⟩
  rcases mem_reachable_cases hT with rfl | ⟨T', ⟨a, E⟩, rfl⟩
  · exact Set.inter_subset_right
  · exact Set.union_subset Set.inter_subset_right Set.inter_subset_right

theorem partsTauImage_subset_powerset (i : Fin k) :
    A.partsTauImage part bnd P hP i ⊆ 𝒫 (P i) := by
  rintro _ ⟨T, -, a, rfl⟩
  exact Set.inter_subset_right

/-- Lemma `parts_size`: `|Uᵖ_i| ≤ 2^{|P_i|}`. -/
theorem ncard_partsClosure_le [Finite Q] (i : Fin k) :
    (A.partsClosure part bnd P hP i).ncard ≤ 2 ^ (P i).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_powerset]
  exact Set.ncard_le_ncard (partsClosure_subset_powerset hP i) (Set.toFinite _)

/-- Lemma `parts_size`: `|Tᵖ_i| ≤ 2^{|P_i|}`. -/
theorem ncard_partsTauImage_le [Finite Q] (i : Fin k) :
    (A.partsTauImage part bnd P hP i).ncard ≤ 2 ^ (P i).ncard := by
  rw [← Set.ncard_powerset]
  exact Set.ncard_le_ncard (partsTauImage_subset_powerset hP i) (Set.toFinite _)

variable (hB : A.IsBoundary part bnd) (hPb : ∀ i, P i ⊆ bag part bnd i)
include hB hPb

theorem compClose_inter_part (i : Fin k) (S : Set Q) :
    A.compClose part i S ∩ P i = A.eclose S ∩ P i := by
  rw [← Set.inter_eq_right.mpr (hPb i), ← Set.inter_assoc, ← Set.inter_assoc,
    compClose_inter_bag]

theorem partsClosure_subset_kernels (i : Fin k) :
    Subtype.val '' A.partsClosure part bnd P hP i ⊆
      (· ∩ P i) '' A.bndKernels part bnd i := by
  have hbag : ∀ T : Set Q, T ∩ bag part bnd i ∩ P i = T ∩ P i := fun T => by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr (hPb i)]
  rintro _ ⟨T, hT, rfl⟩
  rcases mem_reachable_cases hT with rfl | ⟨T', ⟨a, E⟩, rfl⟩
  · exact ⟨_, eclose_inter_bag_mem hB i (start_subset_essential.trans Set.subset_union_left),
      hbag _⟩
  · refine ⟨A.eclose (A.stepSet T'.1 a ∪ (E.1 ∩ bnd i)) ∩ bag part bnd i,
      eclose_inter_bag_mem hB i (Set.union_subset_union
        (stepSet_subset_essential T'.1 a) (Set.inter_subset_left.trans E.2)), ?_⟩
    show A.eclose (A.stepSet T'.1 a ∪ (E.1 ∩ bnd i)) ∩ bag part bnd i ∩ P i =
      A.compClose part i (A.stepSet T'.1 a) ∩ P i ∪ A.eclose (E.1 ∩ bnd i) ∩ P i
    rw [hbag, eclose_union, Set.union_inter_distrib_right, compClose_inter_part hB hPb]

theorem partsTauImage_subset_kernels (i : Fin k) :
    A.partsTauImage part bnd P hP i ⊆ (· ∩ P i) '' A.bndKernels part bnd i := by
  rintro _ ⟨T, -, a, rfl⟩
  refine ⟨A.eclose (A.stepSet T.1 a) ∩ bag part bnd i, eclose_inter_bag_mem hB i
    ((stepSet_subset_essential T.1 a).trans Set.subset_union_left), ?_⟩
  show A.eclose (A.stepSet T.1 a) ∩ bag part bnd i ∩ P i =
    A.compClose part i (A.stepSet T.1 a) ∩ P i
  rw [Set.inter_assoc, Set.inter_eq_right.mpr (hPb i), compClose_inter_part hB hPb]

/-- Lemma `parts_size`: `|Uᵖ_i| ≤ 2^{m_i + |X_i|}`. -/
theorem ncard_partsClosure_le_kernels [Finite Q] (i : Fin k) :
    (A.partsClosure part bnd P hP i).ncard ≤
      2 ^ ((A.essential ∩ {q | part q = some i}).ncard + (bnd i ∩ sepX part).ncard) := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact ((Set.ncard_le_ncard (partsClosure_subset_kernels hP hB hPb i) (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))).trans (ncard_bndKernels_le i)

/-- Lemma `parts_size`: `|Tᵖ_i| ≤ 2^{m_i + |X_i|}`. -/
theorem ncard_partsTauImage_le_kernels [Finite Q] (i : Fin k) :
    (A.partsTauImage part bnd P hP i).ncard ≤
      2 ^ ((A.essential ∩ {q | part q = some i}).ncard + (bnd i ∩ sepX part).ncard) :=
  ((Set.ncard_le_ncard (partsTauImage_subset_kernels hP hB hPb i) (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))).trans (ncard_bndKernels_le i)

end Size

omit [NeZero k] in
/-- `boundaryCost` bounded through arbitrary exponents `e_i` with `Iᵢ, Jᵢ ≤ 2^{e_i}`. -/
theorem boundaryCost_le_of_exp (nS nQ : ℕ) (e b I J : Fin k → ℕ)
    (hI : ∀ i, I i ≤ 2 ^ e i) (hJ : ∀ i, J i ≤ 2 ^ e i) :
    boundaryCost nS nQ b I J ≤ ∑ i, 3 * (nS + 2 ^ b i + 1) * nQ * 2 ^ e i := by
  refine Finset.sum_le_sum fun i _ => ?_
  have he : 1 ≤ 2 ^ e i := Nat.one_le_two_pow
  have h1 := Nat.mul_le_mul_right (2 * nQ + nS * (2 * nQ)) (hI i)
  have h2 := Nat.mul_le_mul_right (2 ^ b i * (2 * nQ)) (hJ i)
  nlinarith [Nat.zero_le (nS * nQ * 2 ^ e i), Nat.zero_le (2 ^ b i * nQ * 2 ^ e i),
    Nat.mul_le_mul_left nQ he]

/-- Theorem `quasidet_parts`: the per-component construction with parts takes
`O(Σᵢ (|Σ| + 2^{|X_i|})·|Q|·2^{|P_i|})` time, in the cost model of `boundaryCost`. -/
theorem partsCost_le [Finite Q] (hP : ∀ i, P i ⊆ comp part i) :
    boundaryCost (Nat.card α) (Nat.card Q) (fun i => (bnd i ∩ sepX part).ncard)
        (fun i => (A.partsClosure part bnd P hP i).ncard)
        (fun i => (A.partsTauImage part bnd P hP i).ncard) ≤
      ∑ i, 3 * (Nat.card α + 2 ^ (bnd i ∩ sepX part).ncard + 1) * Nat.card Q *
        2 ^ (P i).ncard :=
  boundaryCost_le_of_exp _ _ (fun i => (P i).ncard) _ _ _
    (fun i => ncard_partsClosure_le hP i) (fun i => ncard_partsTauImage_le hP i)

/-- Theorem `quasidet_parts`: the per-component construction with parts takes
`O(Σᵢ (|Σ| + 2^{|X_i|})·|Q|·2^{m_i + |X_i|})` time, as the construction with boundaries. -/
theorem partsCost_le_kernels [Finite Q] (hB : A.IsBoundary part bnd)
    (hPb : ∀ i, P i ⊆ bag part bnd i) :
    boundaryCost (Nat.card α) (Nat.card Q) (fun i => (bnd i ∩ sepX part).ncard)
        (fun i => (A.partsClosure part bnd P (fun i => (hPb i).trans (bag_subset_comp i))
          i).ncard)
        (fun i => (A.partsTauImage part bnd P (fun i => (hPb i).trans (bag_subset_comp i))
          i).ncard) ≤
      ∑ i, 3 * (Nat.card α + 2 ^ (bnd i ∩ sepX part).ncard + 1) * Nat.card Q *
        2 ^ ((A.essential ∩ {q | part q = some i}).ncard + (bnd i ∩ sepX part).ncard) :=
  boundaryCost_le_of_exp _ _ _ _ _ _
    (fun i => ncard_partsClosure_le_kernels _ hB hPb i)
    (fun i => ncard_partsTauImage_le_kernels _ hB hPb i)

/-! ### Owners -/

variable (A part) in
/-- The parts given by an assignment `o` of the active separator states to components:
`P_i = (Q_i ∪ {x ∈ X | o(x) = i}) ∩ Q^act`. -/
def ownerParts (o : Q → Fin k) (i : Fin k) : Set Q :=
  {q | part q = some i ∨ (part q = none ∧ o q = i)} ∩ A.active

/-- Proposition `owner_parts`: if every active separator state `x` belongs to the boundary
`X_{o(x)}` and all of its transitions labelled with symbols into some `Q_i` have `i = o(x)`, then
the owner parts are parts. -/
theorem ownerParts_isParts (o : Q → Fin k)
    (hbnd : ∀ x, part x = none → x ∈ A.active → x ∈ bnd (o x))
    (hfeed : ∀ {x q : Q} {a : α} {i : Fin k}, part x = none → (x, some a, q) ∈ A.delta →
      part q = some i → o x = i) :
    A.IsParts part bnd (A.ownerParts part o) where
  subset_bag i := by
    rintro q ⟨hq | ⟨hq, rfl⟩, ha⟩
    · exact Or.inl hq
    · exact Or.inr ⟨hbnd q hq ha, hq⟩
  interior _ _ h := ⟨Or.inl h.1, h.2⟩
  cover q hq := by
    rcases h : part q with _ | i
    · exact ⟨o q, Or.inr ⟨h, rfl⟩, hq⟩
    · exact ⟨i, Or.inl h, hq⟩
  feed hx hd hq := ⟨Or.inr ⟨hx, hfeed hx hd hq⟩, mem_active_of_delta hd⟩

theorem ownerParts_disjoint (o : Q → Fin k) :
    Pairwise (Disjoint on A.ownerParts part o) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  rintro q ⟨hi, -⟩ ⟨hj, -⟩
  rcases hi with hi | ⟨hn, rfl⟩ <;> rcases hj with hj | ⟨hn', rfl⟩
  · exact hij (Option.some_injective _ (hi.symm.trans hj))
  · rw [hi] at hn'; cases hn'
  · rw [hj] at hn; cases hn
  · exact hij rfl

theorem iUnion_ownerParts (o : Q → Fin k) : ⋃ i, A.ownerParts part o i = A.active := by
  ext q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, -, h⟩; exact h
  · intro h
    rcases hq : part q with _ | i
    · exact ⟨o q, Or.inr ⟨hq, rfl⟩, h⟩
    · exact ⟨i, Or.inl hq, h⟩

/-- Proposition `owner_parts`: the owner parts store every active state exactly once,
`Σᵢ |P_i| = |Q^act|`. -/
theorem sum_ncard_ownerParts [Finite Q] (o : Q → Fin k) :
    ∑ i, (A.ownerParts part o i).ncard = A.active.ncard := by
  rw [← iUnion_ownerParts (A := A) (part := part) o,
    Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) (ownerParts_disjoint o),
    finsum_eq_sum_of_fintype]

/-- Proposition `owner_parts`, converse: if pairwise disjoint parts exist, then no separator state
has transitions labelled with symbols into two different components. -/
theorem eq_of_mem_disjoint_parts (hB : A.IsBoundary part bnd) (hP : A.IsParts part bnd P)
    (hdisj : Pairwise (Disjoint on P)) {x q q' : Q} {a a' : α} {i j : Fin k}
    (h : (x, some a, q) ∈ A.delta) (hq : part q = some i)
    (h' : (x, some a', q') ∈ A.delta) (hq' : part q' = some j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (hdisj hij) (hP.mem_of_delta hB h hq) (hP.mem_of_delta hB h' hq')

end FSA

end Sqdfsa
