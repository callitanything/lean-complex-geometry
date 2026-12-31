module

public import ComplexGeometry.Fibration.Adjunction.FiberAdjunction
public import ComplexGeometry.LineBundle.Root.Canonical.CanonicalFrame
public import ComplexGeometry.LineBundle.Root.Pullback

/-!
# Restricting an ambient canonical cover to a smooth fiber

Adjunction identifies the fiber's canonical roots with the roots of
the restricted ambient line. The resulting map is holomorphic into
the ambient root space.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.CanonicalRoot

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {X M B : Type*}
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D)
variable {i : X → M} {p : M → B} {b : B}
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ i)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hc : ∀ x, p (i x) = b)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) i x))
  (hsur : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p (i x)))

variable {n : ℕ} {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

/-- The canonical cover on the fiber with its induced frame. -/
abbrev FiberRoot (s : canonicalPower E M n) (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0) :=
  CanonicalRoot (restrictToFiber e hi hp hc hinj hsur n s) hn
    (fun x ↦ (restrictToFiber_ne_zero_iff e hi hp hc hinj hsur n s x).mpr (hs (i x)))

/-- Transport to the roots of the restricted ambient line and forget the
fiber coordinate. -/
def fromFiber :
    (FiberRoot e hi hp hc hinj hsur s hn hs) → CanonicalRoot s hn hs :=
  (lineRootEquiv s hn hs).symm ∘
    LineCocycle.Root.fromPullback (s := asLineFrame s) (hn := hn) (hs := fun x ↦ hs x) hi ∘
      (LineCocycle.Root.canonicalEquiv (s := LineCocycle.Root.pullbackFrame hi (asLineFrame s))
        (hn := hn) (hs := fun x ↦ hs (i x)) (fiberAdjunction e hi hp hc hinj hsur)).symm

@[simp]
theorem base_fromFiber (r : (FiberRoot e hi hp hc hinj hsur s hn hs)) :
    (fromFiber e hi hp hc hinj hsur r).base = i r.base := by
  rfl

theorem value_fromFiber (r : (FiberRoot e hi hp hc hinj hsur s hn hs)) :
    (fromFiber e hi hp hc hinj hsur r).value =
      (fiberJacobian e i p r.base)⁻¹ * r.value := by
  rfl

theorem fromFiber_smul (ζ : rootsOfUnity n ℂ) (r : (FiberRoot e hi hp hc hinj hsur s hn hs)) :
    fromFiber e hi hp hc hinj hsur (ζ • r) = ζ • fromFiber e hi hp hc hinj hsur r := by
  apply CanonicalRoot.ext
  · simp only [base_fromFiber, base_smul]
  · simp only [value_fromFiber, base_smul, value_smul]
    ring

theorem range_fromFiber :
    Set.range (fromFiber (s := s) (hn := hn) (hs := hs) e hi hp hc hinj hsur) = base ⁻¹' Set.range i := by
  let Q := LineCocycle.Root.canonicalEquiv
    (s := LineCocycle.Root.pullbackFrame hi (asLineFrame s))
    (hn := hn) (hs := fun x ↦ hs (i x)) (fiberAdjunction e hi hp hc hinj hsur)
  have hq : Surjective Q.symm := Q.symm.surjective
  have hr := LineCocycle.Root.range_fromPullback (s := asLineFrame s) (hn := hn) (hs := fun x ↦ hs x) hi
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.base, rfl⟩
  · intro h
    have hh : lineRootEquiv s hn hs r ∈ Set.range
        (LineCocycle.Root.fromPullback (s := asLineFrame s) (hn := hn) (hs := fun x ↦ hs x) hi) := by
      rw [hr]
      exact h
    obtain ⟨z, hz⟩ := hh
    obtain ⟨x, hx⟩ := hq z
    refine ⟨x, ?_⟩
    change (lineRootEquiv s hn hs).symm (LineCocycle.Root.fromPullback hi (Q.symm x)) = r
    rw [hx, hz]
    exact (lineRootEquiv s hn hs).symm_apply_apply r

theorem isEmbedding_fromFiber (he : Topology.IsEmbedding i) :
    Topology.IsEmbedding (fromFiber (s := s) (hn := hn) (hs := hs) e hi hp hc hinj hsur) := by
  exact (lineRootEquiv s hn hs).symm.toHomeomorph.isEmbedding.comp
    ((LineCocycle.Root.isEmbedding_fromPullback (s := asLineFrame s) (hn := hn) (hs := fun x ↦ hs x) hi he).comp
      (LineCocycle.Root.canonicalEquiv (s := LineCocycle.Root.pullbackFrame hi (asLineFrame s))
        (hn := hn) (hs := fun x ↦ hs (i x)) (fiberAdjunction e hi hp hc hinj hsur)).symm.toHomeomorph.isEmbedding)

theorem contMDiff_fromFiber :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (fromFiber (s := s) (hn := hn) (hs := hs) e hi hp hc hinj hsur) := by
  exact (lineRootEquiv s hn hs).symm.contMDiff.comp
    ((LineCocycle.Root.contMDiff_fromPullback (s := asLineFrame s) (hn := hn) (hs := fun x ↦ hs x) hi).comp
      (LineCocycle.Root.canonicalEquiv (s := LineCocycle.Root.pullbackFrame hi (asLineFrame s))
        (hn := hn) (hs := fun x ↦ hs (i x)) (fiberAdjunction e hi hp hc hinj hsur)).symm.contMDiff)

end ComplexGeometry.CanonicalRoot
