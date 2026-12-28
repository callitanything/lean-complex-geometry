module

public import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.Fibration.RegularFibre.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection

/-!
# Restriction of a line bundle section from a tube to a regular fibre

The line can be arbitrary. Use the original fibre, even if other
fibres of the map are singular.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M B ι : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  (L : LineCocycle E M ι)
  (e : E ≃ₗ[ℂ] F × D) {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  {U : Opens B} (b : U)
  (hd : ∀ x, p x = b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

def restrictToRegularFibre :
    let C := regularFibreAtlas e hp b.val hd
    letI := C.chartedSpace
    letI := C.isManifold
    L.sectionsOn (fibreTube hp.continuous U) →ₗ[ℂ] (L.pullback C.contMDiff_val).sections := by
  let C := regularFibreAtlas e hp b.val hd
  letI := C.chartedSpace
  letI := C.isManifold
  exact (L.restrict (fibreTube hp.continuous U)).pullbackSections
    (contMDiff_fibreToTube hp b C.contMDiff_val)

@[simp] theorem restrictToRegularFibre_apply (s : L.sectionsOn (fibreTube hp.continuous U))
    (x : ↥(p ⁻¹' {b.val})) :
    (L.restrictToRegularFibre e hp b hd s).val x = s.val (fibreToTube hp b x) := by
  rfl

theorem restrictToRegularFibre_ne_zero_iff (s : L.sectionsOn (fibreTube hp.continuous U)) :
    L.restrictToRegularFibre e hp b hd s ≠ 0 ↔
      ∃ x, tubeProjection hp.continuous U x = b ∧ s.val x ≠ 0 := by
  constructor
  · intro hs
    have hex : ∃ x, (L.restrictToRegularFibre e hp b hd s).val x ≠ 0 := by
      by_contra hn
      apply hs
      apply Subtype.ext
      funext x
      simpa using not_exists.mp hn x
    obtain ⟨x, hx⟩ := hex
    exact ⟨fibreToTube hp b x, tubeProjection_fibreToTube hp b x, by simpa using hx⟩
  · rintro ⟨x, hx, hs⟩ hzero
    have hx' : x ∈ range (fibreToTube hp b) := by
      rw [range_fibreToTube]
      exact hx
    obtain ⟨y, rfl⟩ := hx'
    apply hs
    have h := congrFun (congrArg Subtype.val hzero) y
    simpa using h

theorem surjective_restrictToRegularFibre_of_finrank_one
    (hr : let C := regularFibreAtlas e hp b.val hd
          letI := C.chartedSpace
          letI := C.isManifold
          finrank ℂ (L.pullback C.contMDiff_val).sections = 1)
    {s : L.sectionsOn (fibreTube hp.continuous U)}
    (hs : L.restrictToRegularFibre e hp b hd s ≠ 0) :
    Surjective (L.restrictToRegularFibre e hp b hd) := by
  intro y
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hs).mp hr y
  refine ⟨c • s, ?_⟩
  simpa using hc

theorem nowhere_zero_on_fibre_of_torsion
    [CompactSpace ↥(p ⁻¹' {b.val})] [PreconnectedSpace ↥(p ⁻¹' {b.val})]
    (ht : let C := regularFibreAtlas e hp b.val hd
          letI := C.chartedSpace
          letI := C.isManifold
          (L.pullback C.contMDiff_val).IsTorsion)
    {s : L.sectionsOn (fibreTube hp.continuous U)}
    (hs : L.restrictToRegularFibre e hp b hd s ≠ 0) :
    ∀ x, tubeProjection hp.continuous U x = b → s.val x ≠ 0 := by
  intro x hx
  have hx' : x ∈ range (fibreToTube hp b) := by
    rw [range_fibreToTube]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  let C := regularFibreAtlas e hp b.val hd
  let := C.chartedSpace
  let := C.isManifold
  have hn := ht.nowhere_zero hs y
  simpa using hn

end ComplexGeometry.LineCocycle
