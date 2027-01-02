module

public import ComplexGeometry.Divisor.Factorization.FactorPatch
import ComplexGeometry.AnalyticSet.Equation.ReducedNonzero
import ComplexGeometry.Manifold.Open.LocalOpenTarget
public import ComplexGeometry.Divisor.Equation.CartierEquations
import ComplexGeometry.AnalyticSet.Equation.MarkedPair
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Equations on a neighborhood of the union of the patch centers

Each pair of multiplicities gives an effective Cartier divisor on the
covered open. The patch centers remain in the open so that restricting
to a smaller neighborhood preserves the transverse arcs.
-/

@[expose] public noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {T : M → ℂ} {s : L.sections} {U : Opens M}

/-- A family of patches covering an open containing all their centers. -/
structure FactorCover (T : M → ℂ) (s : L.sections) (U : Opens M) (I : Type*) where
  patch : I → FactorPatch T s
  center_mem : ∀ i, (patch i).center ∈ U
  indexAt : U → I
  mem_domain : ∀ x : U, x.val ∈ (patch (indexAt x)).domain

namespace FactorCover

variable (C : FactorCover T s U I)

/-- A single set of pairs for the entire neighborhood. -/
def weights [Fintype I] : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion fun i ↦ Finset.univ.image (C.patch i).weight

theorem mem_weights [Fintype I] {w : ℕ × ℕ} :
    w ∈ C.weights ↔ ∃ i j, (C.patch i).weight j = w := by
  classical
  simp [weights]

theorem nonempty_weights [Fintype I] [Nonempty I] : Nonempty C.weights := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := (C.patch i).nonempty
  exact ⟨⟨(C.patch i).weight j, C.mem_weights.mpr ⟨i, j, rfl⟩⟩⟩

theorem positive [Fintype I] (w : C.weights) : 0 < w.val.1 := by
  obtain ⟨i, j, hij⟩ := C.mem_weights.mp w.property
  rw [← hij]
  exact (C.patch i).positive j

include C in
theorem frequently_ne_zero (x : U) : ∃ᶠ y in 𝓝 x, T y.val ≠ 0 := by
  exact (frequently_open_iff (U := U) (x := x) (P := fun y ↦ T y ≠ 0)).mpr
    ((C.patch (C.indexAt x)).pair x.val (C.mem_domain x)).frequently_ne_zero

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

include C in
theorem regular (x : U) : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ T x.val := by
  exact ((C.patch (C.indexAt x)).pair x.val (C.mem_domain x)).regular_first

theorem regular_equation (i : I) (w : ℕ × ℕ) (x : U) (hx : x.val ∈ (C.patch i).domain) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ ((C.patch i).equation w ∘ (Subtype.val : U → M)) x := by
  exact (((C.patch i).pair x.val hx).regular_marked w).comp x (contMDiff_subtypeVal x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem nonzero_equation (i : I) (w : ℕ × ℕ) (x : U) (hx : x.val ∈ (C.patch i).domain) :
    ∃ᶠ y in 𝓝 x, (C.patch i).equation w y.val ≠ 0 := by
  have hpair := (C.patch i).pair x.val hx
  apply (frequently_open_iff (U := U) (x := x)
    (P := fun y ↦ (C.patch i).equation w y ≠ 0)).mpr
  exact (hpair.frequently_ne_zero.and_eventually ((C.patch i).domain.isOpen.mem_nhds hx)).mono
    (fun y hy ↦ ((C.patch i).pair y hy.2).marked_ne_zero hy.1 w)

theorem agree (i j : I) (w : ℕ × ℕ) (x : U)
    (hi : x.val ∈ (C.patch i).domain) (hj : x.val ∈ (C.patch j).domain) :
    LocallyAssociatedAt E ((C.patch i).equation w ∘ (Subtype.val : U → M))
      ((C.patch j).equation w ∘ Subtype.val) x := by
  exact ((C.patch i).agree (C.patch j) hi hj w).comp (contMDiff_subtypeVal x) rfl

/-- The equations of all factors with the prescribed pair of exponents. -/
def divisor (w : ℕ × ℕ) : CartierEquations E U I where
  domain i := ⟨Subtype.val ⁻¹' (C.patch i).domain,
    (C.patch i).domain.isOpen.preimage continuous_subtypeVal⟩
  indexAt := C.indexAt
  mem_domain := C.mem_domain
  equation i := (C.patch i).equation w ∘ Subtype.val
  regular i := C.regular_equation i w
  nonzero i := C.nonzero_equation i w
  agree i j := C.agree i j w

variable [Fintype I]

/-- The line of all local branches carrying one weight. -/
def line (w : C.weights) : LineCocycle E U I := (C.divisor w.val).line

/-- The canonical section of the line of a weight. -/
def component (w : C.weights) : (C.line w).sections := (C.divisor w.val).canonicalSection

theorem coeff_component (w : C.weights) {x : U} {i : I} (hx : x.val ∈ (C.patch i).domain) :
    (C.line w).coeff (C.component w).val i x = (C.patch i).equation w.val x.val := by
  exact (C.divisor w.val).coeff_canonicalSection hx

end FactorCover
end ComplexGeometry.LineCocycle
