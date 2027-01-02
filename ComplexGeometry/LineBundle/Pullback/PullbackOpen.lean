module

public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Tactic.TypeStar
public import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Analysis.Complex.Basic
public import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.Topology.Covering.Homology.CoveringRetraction

/-!
# Pullback of sections over opens

The representative on an open can be tested in ambient frames. Pullback
uses the original indices and respects restriction over the base.
-/

@[expose] public noncomputable section

open CategoryTheory Function Opposite TopologicalSpace Set
open scoped ContDiff Manifold

namespace ComplexGeometry.LineCocycle

variable {E D ι M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace D B]
  {p : M → B} (L : LineCocycle D B ι) (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)

theorem mem_sectionsOn_iff_coeff {U : Opens B} {f : B → ℂ} :
    f ∘ (Subtype.val : U → B) ∈ L.sectionsOn U ↔
      ∀ i, ContMDiffOn 𝓘(ℂ, D) 𝓘(ℂ) ∞ (L.coeff f i) (↑U ∩ ↑(L.domain i)) := by
  rw [(L.restrict U).mem_sections_iff]
  constructor
  · intro h i y hy
    let z : U := ⟨y, hy.1⟩
    have hz : z ∈ (L.restrict U).domain i := hy.2
    have hh := (h i z hz).contMDiffAt (((L.restrict U).domain i).isOpen.mem_nhds hz)
    have hh' : ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ) ∞ ((L.coeff f i) ∘ Subtype.val) z := hh
    exact (contMDiffAt_subtype_iff.mp hh').contMDiffWithinAt
  · intro h i z hz
    have hy : z.val ∈ (U : Set B) ∩ (L.domain i : Set B) := ⟨z.property, hz⟩
    have hh := (h i z.val hy).contMDiffAt ((U.isOpen.inter (L.domain i).isOpen).mem_nhds hy)
    have hh' : ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ) ∞ ((L.coeff f i) ∘ Subtype.val) z :=
      contMDiffAt_subtype_iff.mpr hh
    exact hh'.contMDiffWithinAt

/-- Pull back over one open, using its full inverse image. -/
def pullbackOn (U : Opens B) :
    L.sectionsOn U →ₗ[ℂ] (L.pullback hp).sectionsOn (fiberTube hp.continuous U) :=
  (L.restrict U).pullbackSections (contMDiff_tubeProjection hp U)

/-- On an open, pullback of a section is composition with the tube projection in the pulled-back frames. -/
@[simp]
theorem pullbackOn_apply {U : Opens B} (s : L.sectionsOn U)
    (x : fiberTube hp.continuous U) :
    (L.pullbackOn hp U s).val x = s.val (tubeProjection hp.continuous U x) := by
  rfl

theorem pullbackOn_restrict {U V : Opens B} (h : U ≤ V) (s : L.sectionsOn V) :
    L.pullbackOn hp U (L.restrictSections h s) =
      (L.pullback hp).restrictSections (show fiberTube hp.continuous U ≤
        fiberTube hp.continuous V from fun _ x ↦ h x) (L.pullbackOn hp V s) := by
  rfl

end ComplexGeometry.LineCocycle
