module

import ComplexGeometry.Surface.Fibration.Divisor.FiberDegreeEvaluation
import ComplexGeometry.Surface.Fibration.Primitive.SeparatedPower
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ZariskiLemma

/-!
# The vertical part of the canonical evaluation on a relatively minimal surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)
  [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2)

namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fiberDivisorSection hp b))
  [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p) (hm : IsRelativelyMinimal E p)
  {S : Set B} (hS : S.Finite)
  {u : (A.pullback hp).Hom (canonicalLine E X)}
  (h : ∀ x, p x ∉ S → u.val x ≠ 0)

omit [T2Space X] [CompactSpace X] [CompactSpace B] [ConnectedSpace B]
    [PreconnectedSpace X] [Nontrivial B] [IsManifold 𝓘(ℂ) ∞ B] in
include hS in
theorem exists_outside_finite_on_curve (b : B) : ∃ c : B, c ∉ S := by
  let : (𝓝[≠] b).NeBot := nhdsNE_neBot_curve b
  have ho : (S \ {b})ᶜ ∈ 𝓝 b := (hS.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  have hu : ∀ᶠ c in 𝓝[≠] b, c ∉ S \ {b} := mem_nhdsWithin_of_mem_nhds ho
  have hn : ∀ᶠ c in 𝓝[≠] b, c ≠ b := self_mem_nhdsWithin
  obtain ⟨c,hc,hc'⟩ := (hu.and hn).exists
  exact ⟨c,fun he ↦ hc ⟨he,hc'⟩⟩

omit [CompactSpace B] [ConnectedSpace B] [T2Space X] in
include hs in
theorem of_surjective_fiber : IsCompactDivisor (fiberDivisorSection hp b) := by
  obtain ⟨c,hc⟩ := exists_ne b
  obtain ⟨x,hx⟩ := hs c
  exact compact_fiberDivisorSection hp b hp.continuous.isProperMap
    ⟨x,hx.symm ▸ hc⟩

include hs hS h

theorem canonical_degree_of_vertical : D.degree d (canonicalLine E X) = 0 := by
  obtain ⟨c,hc⟩ := exists_outside_finite_on_curve hS b
  exact D.degree_eq_zero_of_evaluation_at hp b A d c (of_surjective_fiber hp c hs)
    (u := u) (fun x hx ↦ h x (hx.symm ▸ hc))

variable (hc : IsConnected (p ⁻¹' {b}))

include hm hc in
theorem vertical_component_degree :
    ∀ i, (D.componentDivisor i).degree d ((A.pullback hp).homLine (canonicalLine E X)) = 0 := by
  obtain ⟨c,hc'⟩ := exists_outside_finite_on_curve hS b
  exact D.evaluation_component_degree_zero hp b A d hc hm c (of_surjective_fiber hp c hs)
    (u := u) (fun x hx ↦ h x (hx.symm ▸ hc'))

variable [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]

include hm hc d in
/-- Remove the part over a chosen value as a power of the primitive
equation. The remaining section is defined on the entire surface. -/
theorem exists_vertical_canonical_factor :
    ∃ (n : ℕ) (f : (D.primitiveLine.power n).Hom
        ((A.pullback hp).homLine (canonicalLine E X))),
      f.mapSections (D.primitiveLine.powSection D.primitiveSection n) = u ∧
      ∀ x, f.val x = 0 → p x ∈ S \ {b} := by
  obtain ⟨c,hc'⟩ := exists_outside_finite_on_curve hS b
  obtain ⟨x,hx⟩ := hs c
  have hu : u ≠ 0 := fun he ↦ h x (hx.symm ▸ hc') (congrFun (congrArg Subtype.val he) x)
  have hu' := IsCompactDivisor.of_dense (LineCocycle.dense_nonzero hu)
  have hd : Disjoint {x | (fiberDivisorSection hp b).val x = 0} (p ⁻¹' (S \ {b})) :=
    Set.disjoint_left.mpr fun y hy hy' ↦ hy'.2 ((fiberDivisorSection_zero_iff hp b y).mp hy)
  have hsub : {x | u.val x = 0} ⊆ {x | (fiberDivisorSection hp b).val x = 0} ∪
      p ⁻¹' (S \ {b}) := by
    intro y hy
    by_cases he : p y = b
    · exact Or.inl ((fiberDivisorSection_zero_iff hp b y).mpr he)
    exact Or.inr ⟨Classical.byContradiction fun hn ↦ h y hn hy,he⟩
  obtain ⟨n,f,hf,ht⟩ := D.exists_factor_primitive_pow d (connected_fiber_support hp b hc)
    (D.component_degree_fiber hp b d) hu' (hS.sdiff.isClosed.preimage hp.continuous) hd hsub
    (D.vertical_component_degree hp b A d hs hm hS h hc)
  exact ⟨n,f,hf,fun _ hy ↦ ht hy⟩

end LineCocycle.IsCompactDivisor

end ComplexGeometry
