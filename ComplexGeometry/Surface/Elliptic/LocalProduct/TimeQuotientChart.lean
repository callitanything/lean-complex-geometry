module

import ComplexGeometry.Surface.Elliptic.LocalProduct.ScaledTimeQuotient
import ComplexGeometry.Surface.Elliptic.LocalProduct.TimeQuotientRelation
import ComplexGeometry.Manifold.Quotient.PartialQuotient
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Local trivialization from the fibers of an orbit map
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B C D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace D B] [TopologicalSpace C] [ChartedSpace D C]
  {p : X → B} {P : ℂ × B → X} {q : B → C} {U : Set B} {a : B → ℂ}
  (L : Submodule ℤ ℂ) [DiscreteTopology L]
  (hq : IsLocalDiffeomorph 𝓘(ℂ,D) 𝓘(ℂ,D) ∞ q) (hi : Injective q)
  (ho : IsOpen U) (ha : ∀ b ∈ U, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ a b ∧ a b ≠ 0)

include hq hi ho ha in
theorem exists_timeQuotientChart (hu : U.Nonempty)
    (hP : ∀ x : ℂ × B, x.2 ∈ U → IsLocalDiffeomorphAt
      (𝓘(ℂ).prod 𝓘(ℂ,D)) 𝓘(ℂ,E) ∞ P x)
    (hπ : ∀ t, ∀ b ∈ U, p (P (t,b)) = b)
    (hs : ∀ b ∈ U, ∀ x, p x = b → ∃ t, P (t,b) = x)
    (he : ∀ b ∈ U, ∀ s t, P (s,b) = P (t,b) ↔ (a b)⁻¹ * (s - t) ∈ L) :
    ∃ e : PartialDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ,D).prod 𝓘(ℂ)) X
      (C × AddAction.orbitRel.Quotient L ℂ) ∞,
      e.source = (q ∘ p) ⁻¹' (q '' U) ∧ e.target = (q '' U) ×ˢ univ ∧
        ∀ x ∈ e.source, (e x).1 = q (p x) := by
  obtain ⟨b,hb⟩ := hu
  let Q := fun y : ℂ × B ↦ (q y.2,translationProjection L ((a y.2)⁻¹ * y.1))
  have hQ (x : ℂ × B) (hx : x ∈ univ ×ˢ U) : IsLocalDiffeomorphAt
      (𝓘(ℂ).prod 𝓘(ℂ,D)) (𝓘(ℂ,D).prod 𝓘(ℂ)) ∞ Q x :=
    isLocalDiffeomorphAt_timeQuotient L hq ho ha x hx.2
  obtain ⟨e,h₁,h₂,h₃⟩ := exists_partialDiffeomorph_of_same_fibers_on (s := univ ×ˢ U)
    (fun x hx ↦ hP x hx.2)
    hQ (isOpen_univ.prod ho) ⟨(0,b),mem_univ _,hb⟩ (orbitCoordinate_eq_iff L hi hπ he)
  refine ⟨e,h₁.trans (image_orbitCoordinate hi hπ hs),h₂.trans (image_timeQuotient L ha),?_⟩
  rw [h₁]
  rintro _ ⟨⟨t,c⟩,hc,rfl⟩
  rw [h₃ _ hc,hπ t c hc.2]

end ComplexGeometry
