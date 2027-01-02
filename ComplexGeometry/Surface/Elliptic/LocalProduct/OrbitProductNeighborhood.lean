module

import ComplexGeometry.Surface.Elliptic.LocalProduct.OrbitProductChart
import ComplexGeometry.Manifold.Submersion.SubmersionSection
public import ComplexGeometry.Manifold.Flow.Global.TimePeriods
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Constructing a local product from a holomorphic scale of the return lattice
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEntireFiberFlow

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B D : Type*} [TopologicalSpace B] [NormedAddCommGroup D]
  [NormedSpace ℂ D] [ChartedSpace D B]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,D) ∞ B]
  {p : X → B} {V : X → E} {U : Set B} {F : ℂ → X → X} {b : B}
  {σ : B → X} {t : ℂ}
  (e : E ≃ₗ[ℂ] ℂ × D) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p)
  (hF : IsEntireFiberFlow p V U F) (ho : IsOpen U)
  (hd : ∀ y, p y ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) p y))
  (hn : ∀ y, p y ∈ U → V y ≠ 0)
  (hc : ∀ c ∈ U, IsPreconnected (p ⁻¹' {c}))

  {C : Type*} [TopologicalSpace C] [ChartedSpace D C]
  {q : B → C} (hq : IsLocalDiffeomorph 𝓘(ℂ,D) 𝓘(ℂ,D) ∞ q) (hi : Injective q)
  (L : Submodule ℤ ℂ) [DiscreteTopology L] {a : B → ℂ}

include e hp hF ho hd hn hc hq hi

/-- A regular value in the image suffices. The open set obtained in the
base can be chosen inside the image of the specified flow domain. -/
theorem exists_productChart (hb : b ∈ U) (hs : b ∈ range p)
    (ha : ∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ a c ∧ a c ≠ 0 ∧
      (c ∈ U → ∀ t, a c * t ∈ timePeriods p F c ↔ t ∈ L)) :
    ∃ Z : Set C, IsOpen Z ∧ q b ∈ Z ∧ Z ⊆ q '' U ∧
      ∃ e : PartialDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ,D).prod 𝓘(ℂ)) X
        (C × AddAction.orbitRel.Quotient L ℂ) ∞,
        e.source = (q ∘ p) ⁻¹' Z ∧ e.target = Z ×ˢ univ ∧ ∀ x ∈ e.source, (e x).1 = q (p x) := by
  obtain ⟨x,rfl⟩ := hs
  obtain ⟨S,σ,hx,-,hσ,hπ⟩ := exists_local_section_of_surjective_mfderiv e hp (hd x hb)
  obtain ⟨W,hw,hwo,hwx⟩ := mem_nhds_iff.mp
    (((ho.eventually_mem hb).and (S.isOpen.eventually_mem hx)).and ha)
  have hsub : W ⊆ U := fun _ hc ↦ (hw hc).1.1
  refine ⟨q '' W, hq.isOpenMap W hwo,mem_image_of_mem _ hwx,image_mono hsub,?_⟩
  apply hF.exists_productChartOn e hp ho hd hn hc hq hi L (σ := σ) (a := a)
    hwo ⟨_,hwx⟩ hsub
  · exact fun c h ↦ ⟨hσ.contMDiffAt (S.isOpen.mem_nhds (hw h).1.2),hπ c (hw h).1.2⟩
  · exact fun c h ↦ ⟨(hw h).2.1,(hw h).2.2.1⟩
  · exact fun c h ↦ (hw h).2.2.2 (hsub h)

end ComplexGeometry.IsEntireFiberFlow
