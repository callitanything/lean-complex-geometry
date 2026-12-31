module

public import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection

/-!
# Restriction of a line bundle section from a tube to a regular fiber

The line can be arbitrary. Use the original fiber, even if other
fibers of the map are singular.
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

def restrictToRegularFiber :
    let C := regularFiberAtlas e hp b.val hd
    letI := C.chartedSpace
    letI := C.isManifold
    L.sectionsOn (fiberTube hp.continuous U) →ₗ[ℂ] (L.pullback C.contMDiff_val).sections := by
  let C := regularFiberAtlas e hp b.val hd
  letI := C.chartedSpace
  letI := C.isManifold
  exact (L.restrict (fiberTube hp.continuous U)).pullbackSections
    (contMDiff_fiberToTube hp b C.contMDiff_val)

@[simp] theorem restrictToRegularFiber_apply (s : L.sectionsOn (fiberTube hp.continuous U))
    (x : ↥(p ⁻¹' {b.val})) :
    (L.restrictToRegularFiber e hp b hd s).val x = s.val (fiberToTube hp b x) := by
  rfl

theorem restrictToRegularFiber_ne_zero_iff (s : L.sectionsOn (fiberTube hp.continuous U)) :
    L.restrictToRegularFiber e hp b hd s ≠ 0 ↔
      ∃ x, tubeProjection hp.continuous U x = b ∧ s.val x ≠ 0 := by
  constructor
  · intro hs
    have hex : ∃ x, (L.restrictToRegularFiber e hp b hd s).val x ≠ 0 := by
      by_contra hn
      apply hs
      apply Subtype.ext
      funext x
      simpa using not_exists.mp hn x
    obtain ⟨x, hx⟩ := hex
    exact ⟨fiberToTube hp b x, tubeProjection_fiberToTube hp b x, by simpa using hx⟩
  · rintro ⟨x, hx, hs⟩ hzero
    have hx' : x ∈ range (fiberToTube hp b) := by
      rw [range_fiberToTube]
      exact hx
    obtain ⟨y, rfl⟩ := hx'
    apply hs
    have h := congrFun (congrArg Subtype.val hzero) y
    simpa using h

theorem surjective_restrictToRegularFiber_of_finrank_one
    (hr : let C := regularFiberAtlas e hp b.val hd
          letI := C.chartedSpace
          letI := C.isManifold
          finrank ℂ (L.pullback C.contMDiff_val).sections = 1)
    {s : L.sectionsOn (fiberTube hp.continuous U)}
    (hs : L.restrictToRegularFiber e hp b hd s ≠ 0) :
    Surjective (L.restrictToRegularFiber e hp b hd) := by
  intro y
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hs).mp hr y
  refine ⟨c • s, ?_⟩
  simpa using hc

theorem nowhere_zero_on_fiber_of_torsion
    [CompactSpace ↥(p ⁻¹' {b.val})] [PreconnectedSpace ↥(p ⁻¹' {b.val})]
    (ht : let C := regularFiberAtlas e hp b.val hd
          letI := C.chartedSpace
          letI := C.isManifold
          (L.pullback C.contMDiff_val).IsTorsion)
    {s : L.sectionsOn (fiberTube hp.continuous U)}
    (hs : L.restrictToRegularFiber e hp b hd s ≠ 0) :
    ∀ x, tubeProjection hp.continuous U x = b → s.val x ≠ 0 := by
  intro x hx
  have hx' : x ∈ range (fiberToTube hp b) := by
    rw [range_fiberToTube]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  let C := regularFiberAtlas e hp b.val hd
  let := C.chartedSpace
  let := C.isManifold
  have hn := ht.nowhere_zero hs y
  simpa using hn

end ComplexGeometry.LineCocycle
