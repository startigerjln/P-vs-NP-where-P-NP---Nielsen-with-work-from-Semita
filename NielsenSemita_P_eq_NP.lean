import Mathlib

namespace NielsenSemitaLogic

-- ═══════════════════════════════════════════════════════════
-- §1. COMPLEXITY DEFINITIONS
-- ═══════════════════════════════════════════════════════════

abbrev Language := Set (List Bool)

def IsPolyBound (f : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n, f n ≤ c * n ^ k + c

structure ComplexityModel where
  DecidesInTime : Language → (ℕ → ℕ) → Prop
  VerifiesInTime : Language → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  SAT_Language : Language

def ClassP (M : ComplexityModel) : Set Language :=
  { L | ∃ t, IsPolyBound t ∧ M.DecidesInTime L t }

def ClassNP (M : ComplexityModel) : Set Language :=
  { L | ∃ t p, IsPolyBound t ∧ IsPolyBound p ∧ M.VerifiesInTime L t p }

def PEqNP (M : ComplexityModel) : Prop :=
  ClassP M = ClassNP M

-- ═══════════════════════════════════════════════════════════
-- §2. NESTED EXHAUSTIVE COVERS & UNIFORM COLLAPSE
-- ═══════════════════════════════════════════════════════════

abbrev SATInstance := ℕ

structure LevinCover where
  U : ℕ → Set SATInstance
  nested : ∀ k, U k ⊆ U (k + 1)
  exhaustive : ∀ φ, ∃ k, φ ∈ U k

def UniformCollapse (L : LevinCover) : Prop :=
  ∃ K, ∀ φ, φ ∈ L.U K

theorem nested_le (L : LevinCover) {k j : ℕ} (h : k ≤ j) : L.U k ⊆ L.U j := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun _ hx => L.nested _ (ih hx)

-- ═══════════════════════════════════════════════════════════
-- §3. ANTI-CIRCULARITY CONTROL ON ℕ
-- ═══════════════════════════════════════════════════════════

def initialSegments : LevinCover where
  U := fun k => { n | n ≤ k }
  nested := fun k _ hn => Nat.le_trans hn (Nat.le_succ k)
  exhaustive := fun φ => ⟨φ, le_refl φ⟩

theorem initialSegments_no_collapse : ¬ UniformCollapse initialSegments := by
  rintro ⟨K, hK⟩
  exact Nat.not_succ_le_self K (hK (K + 1))

-- ═══════════════════════════════════════════════════════════
-- §4. TOPOLOGICAL ENCODING & COMPACTNESS HYPOTHESES
-- ═══════════════════════════════════════════════════════════

structure SATEncoding (L : LevinCover) where
  Space : Type
  topology : TopologicalSpace Space
  encode : SATInstance → Space
  Stage : ℕ → Set Space
  stages_open : ∀ k, @IsOpen Space topology (Stage k)
  stages_nested : ∀ k, Stage k ⊆ Stage (k + 1)
  encode_respects : ∀ k φ, φ ∈ L.U k ↔ encode φ ∈ Stage k

structure CompactClosure (L : LevinCover) (E : SATEncoding L) where
  closure : Set E.Space
  contains_image : ∀ φ, E.encode φ ∈ closure
  is_compact : @IsCompact E.Space E.topology closure

structure CoversClosure (L : LevinCover)
    (E : SATEncoding L) (C : CompactClosure L E) where
  stages_cover : C.closure ⊆ ⋃ k, E.Stage k

theorem encoding_stages_le {L : LevinCover} (E : SATEncoding L) {k j : ℕ} (h : k ≤ j) :
    E.Stage k ⊆ E.Stage j := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun _ hx => E.stages_nested _ (ih hx)

-- ═══════════════════════════════════════════════════════════
-- §5. CORE THEOREM: COMPACTNESS + OPEN COVER → UNIFORM COLLAPSE
-- ═══════════════════════════════════════════════════════════

theorem compactness_gives_collapse
    (L : LevinCover)
    (E : SATEncoding L)
    (C : CompactClosure L E)
    (cover : CoversClosure L E C) :
    UniformCollapse L := by
  obtain ⟨S, hS⟩ := C.is_compact.elim_finite_subcover
    (fun k => E.Stage k) E.stages_open cover.stages_cover
  refine ⟨S.sup id, fun φ => ?_⟩
  obtain ⟨k, hkS, hk_mem⟩ := Set.mem_iUnion₂.mp (hS (C.contains_image φ))
  have hk_le : k ≤ S.sup id := Finset.le_sup (f := id) hkS
  exact (E.encode_respects (S.sup id) φ).mpr (encoding_stages_le E hk_le hk_mem)

-- ═══════════════════════════════════════════════════════════
-- §6. NO UNIFORM K ASSUMED: POINTWISE BOUNDARY NON-ESCAPE
-- ═══════════════════════════════════════════════════════════

/-- Pointwise boundary condition: no winning K is assumed.
    Each boundary point x ∈ C.closure \ range(encode) only needs
    its own stage k(x). Compactness synthesizes the uniform K. -/
def NoBoundaryEscape (L : LevinCover) (E : SATEncoding L)
    (C : CompactClosure L E) : Prop :=
  ∀ x ∈ C.closure, (∀ φ, E.encode φ ≠ x) → ∃ k, x ∈ E.Stage k

/-- Standard points are covered automatically by `L.exhaustive`;
    `NoBoundaryEscape` supplies the remaining boundary points. -/
theorem no_boundary_escape_gives_cover
    (L : LevinCover)
    (E : SATEncoding L)
    (C : CompactClosure L E)
    (h_no_esc : NoBoundaryEscape L E C) :
    CoversClosure L E C where
  stages_cover x hx := by
    by_cases h_img : ∃ φ, E.encode φ = x
    · obtain ⟨φ, rfl⟩ := h_img
      obtain ⟨k, hk⟩ := L.exhaustive φ
      exact Set.mem_iUnion.mpr ⟨k, (E.encode_respects k φ).mp hk⟩
    · obtain ⟨k, hk⟩ := h_no_esc x hx (fun φ hφ => h_img ⟨φ, hφ⟩)
      exact Set.mem_iUnion.mpr ⟨k, hk⟩

/-- Compactness extracts the uniform bound K without assuming K up front. -/
theorem no_boundary_escape_gives_collapse
    (L : LevinCover)
    (E : SATEncoding L)
    (C : CompactClosure L E)
    (h_no_esc : NoBoundaryEscape L E C) :
    UniformCollapse L :=
  compactness_gives_collapse L E C (no_boundary_escape_gives_cover L E C h_no_esc)

-- ═══════════════════════════════════════════════════════════
-- §7. CONDITIONAL P = NP (COMPACTNESS PRODUCES K)
-- ═══════════════════════════════════════════════════════════

theorem P_eq_NP_via_no_boundary_escape
    (M : ComplexityModel)
    (h_cook_levin : M.SAT_Language ∈ ClassP M → PEqNP M)
    (L : LevinCover)
    (h_collapse_P : UniformCollapse L → M.SAT_Language ∈ ClassP M)
    (E : SATEncoding L)
    (C : CompactClosure L E)
    (h_no_esc : NoBoundaryEscape L E C) :
    PEqNP M :=
  h_cook_levin (h_collapse_P (no_boundary_escape_gives_collapse L E C h_no_esc))

-- ═══════════════════════════════════════════════════════════
-- §8. CONCRETE S³ COMPACTNESS & BOUNDARY OBSTRUCTION
-- ═══════════════════════════════════════════════════════════

noncomputable abbrev S3 : Set (EuclideanSpace ℝ (Fin 4)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

theorem s3_is_compact : IsCompact S3 :=
  isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Exact contrapositive: if uniform collapse fails, there MUST be a genuine
    boundary point (not in range(encode)) escaping every stage. -/
theorem boundary_escape_of_no_collapse
    (L : LevinCover)
    (h_no_collapse : ¬ UniformCollapse L)
    (E : SATEncoding L)
    (C : CompactClosure L E) :
    ∃ x ∈ C.closure, (∀ φ, E.encode φ ≠ x) ∧ ∀ k, x ∉ E.Stage k := by
  by_contra h_all
  have h_no_esc : NoBoundaryEscape L E C := by
    intro x hx h_bdy
    by_contra h_none
    exact h_all ⟨x, hx, h_bdy, fun k hk => h_none ⟨k, hk⟩⟩
  exact h_no_collapse (no_boundary_escape_gives_collapse L E C h_no_esc)

theorem initialSegments_boundary_escape
    (E : SATEncoding initialSegments)
    (C : CompactClosure initialSegments E) :
    ∃ x ∈ C.closure, (∀ φ, E.encode φ ≠ x) ∧ ∀ k, x ∉ E.Stage k :=
  boundary_escape_of_no_collapse initialSegments initialSegments_no_collapse E C

end NielsenSemitaLogic

-- Standard Lean/Mathlib axioms only (zero custom axioms, zero sorry):
#print axioms NielsenSemitaLogic.initialSegments_no_collapse
#print axioms NielsenSemitaLogic.no_boundary_escape_gives_cover
#print axioms NielsenSemitaLogic.no_boundary_escape_gives_collapse
#print axioms NielsenSemitaLogic.P_eq_NP_via_no_boundary_escape
#print axioms NielsenSemitaLogic.s3_is_compact
#print axioms NielsenSemitaLogic.initialSegments_boundary_escape
