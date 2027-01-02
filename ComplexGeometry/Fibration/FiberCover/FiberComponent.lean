module

public import ComplexGeometry.Fibration.FiberCover.FiberRoot
import ComplexGeometry.Manifold.Canonical.Cover.ComponentVolume
public import ComplexGeometry.Topology.Map.Components.EmbeddedComponent
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover

/-!
# Component covers of a smooth fiber by adjunction

Keep the ambient component fixed and choose a point above the fiber
inside that component. Its stabilizer and the degree of the component
over the fiber can be read on the original covering.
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

variable (a : CanonicalRoot s hn hs) (z : (FiberRoot e hi hp hc hinj hsur s hn hs))
  (he : Topology.IsEmbedding i) (hz : fromFiber e hi hp hc hinj hsur z ∈ connectedComponent a)
  (hconn : IsPreconnected (a.componentBase ⁻¹' Set.range i))

theorem exists_fromFiber_mem_component [T2Space M] [ConnectedSpace M] (x : X) :
    ∃ y : (FiberRoot e hi hp hc hinj hsur s hn hs), fromFiber e hi hp hc hinj hsur y ∈ connectedComponent a ∧ i y.base = i x := by
  obtain ⟨r, hr⟩ := a.surjective_componentBase (i x)
  have hm : r.val ∈ Set.range (fromFiber e hi hp hc hinj hsur) := by
    rw [range_fromFiber]
    exact ⟨x, hr.symm⟩
  obtain ⟨y, hy⟩ := hm
  refine ⟨y, ?_, ?_⟩
  · rw [hy]
    exact r.property
  · calc
      i y.base = (fromFiber e hi hp hc hinj hsur y).base := (base_fromFiber e hi hp hc hinj hsur y).symm
      _ = i x := by rw [hy]; exact hr

include he hz hconn in
theorem preimage_component_fromFiber :
    (fromFiber (s := s) (hn := hn) (hs := hs) e hi hp hc hinj hsur) ⁻¹' connectedComponent a = connectedComponent z := by
  exact preimage_connectedComponent_of_embedding
    (isEmbedding_fromFiber e hi hp hc hinj hsur he)
    (range_fromFiber e hi hp hc hinj hsur) hz hconn

include he hz hconn in
theorem componentGroup_fromFiber : z.componentGroup = a.componentGroup := by
  exact stabilizer_component_of_embedding
    (isEmbedding_fromFiber e hi hp hc hinj hsur he)
    (range_fromFiber e hi hp hc hinj hsur) hz hconn (fromFiber_smul e hi hp hc hinj hsur)

/-- Pointwise realization of a component on the fiber. -/
def fiberComponentHomeomorph
    (he : Topology.IsEmbedding i) (hz : fromFiber e hi hp hc hinj hsur z ∈ connectedComponent a)
    (hconn : IsPreconnected (a.componentBase ⁻¹' Set.range i)) :
    z.component ≃ₜ ↥(a.componentBase ⁻¹' Set.range i) :=
  embeddedComponentHomeomorph (isEmbedding_fromFiber e hi hp hc hinj hsur he)
    (range_fromFiber e hi hp hc hinj hsur) hz hconn

@[simp]
theorem fiberComponentHomeomorph_val (y : z.component) :
    (fiberComponentHomeomorph e hi hp hc hinj hsur a z he hz hconn y).val.val =
      fromFiber e hi hp hc hinj hsur y.val := by
  rfl

theorem fiberComponentHomeomorph_base (y : z.component) :
    a.componentBase (fiberComponentHomeomorph e hi hp hc hinj hsur a z he hz hconn y).val =
      i (z.componentBase y) := by
  rfl

theorem contMDiff_fiberComponentInclusion :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞
      (fun y ↦ (fiberComponentHomeomorph e hi hp hc hinj hsur a z he hz hconn y).val) := by
  apply (ContMDiff.subtypeVal_comp_iff a.component _).mp
  exact (contMDiff_fromFiber e hi hp hc hinj hsur).comp contMDiff_subtypeVal

include he hz hconn in
theorem canonicalOrder_eq_card_of_fiber [T2Space X] [CompactSpace X] [ConnectedSpace X] :
    canonicalOrder F X = Nat.card a.componentGroup := by
  rw [← componentGroup_fromFiber e hi hp hc hinj hsur a z he hz hconn]
  exact z.card_componentGroup_eq_canonicalOrder.symm

end ComplexGeometry.CanonicalRoot
