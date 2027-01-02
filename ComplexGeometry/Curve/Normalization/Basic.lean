module

import ComplexGeometry.Surface.Intersection.Local.IntersectionBranch
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence

/-!
# Finite parametrizations of the normalization of a curve in a surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

/-- A normalization of an embedded curve, formulated using the map from
its smooth (possibly disconnected) curve to the ambient manifold. The
single-sheet and immersion conditions refer to the smooth locus of the
support, independently of any multiplicities of the defining equation. -/
structure IsCurveNormalization (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X B : Type} [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
    (S : Set X) (i : B → X) : Prop where
  holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i
  proper : IsProperMap i
  finite : ∀ x, (i ⁻¹' {x}).Finite
  range_eq : range i = S
  unique : ∀ b, IsHolomorphicSliceAt ℂ ℂ E S (i b) → ∀ c, i c = i b → c = b
  immersion : ∀ b, IsHolomorphicSliceAt ℂ ℂ E S (i b) →
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b)

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i)

include h

theorem mem (b : B) : i b ∈ S := h.range_eq ▸ mem_range_self b

theorem exists_point (hx : x ∈ S) : ∃ b, i b = x := show x ∈ range i from h.range_eq.symm ▸ hx

theorem preimage_finite {D : Set X} (hd : D.Finite) : (i ⁻¹' D).Finite := by
  have hf := hd.biUnion (fun x _ ↦ h.finite x)
  exact hf.subset fun b hb ↦ mem_biUnion hb rfl

theorem eventually_ne [T1Space B] (b : B) : ∀ᶠ c in 𝓝[≠] b, i c ≠ i b := by
  have ho := ((h.finite (i b)).sdiff (t := {b})).isClosed.isOpen_compl
  have hb : b ∈ (i ⁻¹' {i b} \ {b})ᶜ := fun hb ↦ hb.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hb),self_mem_nhdsWithin]
    with c hc hc' he
  exact hc ⟨he,hc'⟩

open LineCocycle

variable {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

theorem vanishingOrder_ne_top [T1Space B] (hs : {y | s.val y = 0} = S)
    (ht : IsolatedCommonZeroAt s t (i b)) :
    (K.pullback h.holomorphic).vanishingOrder (K.pullbackSections h.holomorphic t) b ≠ ⊤ :=
  ht.vanishingOrder_ne_top h.holomorphic
    (Eventually.of_forall fun z ↦ show i z ∈ {y | s.val y = 0} from hs.symm ▸ h.mem z)
    (h.eventually_ne b)

end IsCurveNormalization

end ComplexGeometry
