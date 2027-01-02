module

import ComplexGeometry.Surface.Elliptic.LocalProduct.RegularProductChart
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import ComplexGeometry.Surface.Elliptic.Discriminant.RegularDiscriminant
import ComplexGeometry.Surface.Elliptic.LocalProduct.PeriodHomothety

/-!
# Holomorphic products on the regular locus with one fixed elliptic curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hχ : structureEulerChar E X = 0)
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] {q : B → C}
  (hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hi : Injective q)

include f hm hχ

include hq hi in
theorem exists_regular_productCharts_comp :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∀ b : B, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
        ∃ Z : Set C, IsOpen Z ∧ q b ∈ Z ∧
          ∃ e : PartialDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) X
            (C × AddAction.orbitRel.Quotient L ℂ) ∞,
            e.source = (q ∘ p) ⁻¹' Z ∧ e.target = Z ×ˢ univ ∧ ∀ x ∈ e.source, (e x).1 = q (p x) := by
  obtain ⟨h₁,h₂,h₃⟩ := f.base_properties
  obtain ⟨D⟩ := f.nonempty_periodData hm
  obtain ⟨i,c,hc⟩ := D.exists_flowDomain
  obtain ⟨hd,hl⟩ := D.lattice hc
  refine ⟨_,hd,hl,fun b hb ↦ ?_⟩
  obtain ⟨Z,hZ,hb',-,h⟩ := D.exists_regularProductChart hq hi hχ hc b hb
  exact ⟨Z,hZ,hb',h⟩

theorem exists_regular_productCharts :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∀ b : B, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
        ∃ Z : Set B, IsOpen Z ∧ b ∈ Z ∧
          ∃ e : PartialDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) X
            (B × AddAction.orbitRel.Quotient L ℂ) ∞,
            e.source = p ⁻¹' Z ∧ e.target = Z ×ˢ univ ∧ ∀ x ∈ e.source, (e x).1 = p x :=
  f.exists_regular_productCharts_comp hm hχ (q := id)
    (Diffeomorph.refl 𝓘(ℂ) B ∞).isLocalDiffeomorph injective_id

end ComplexGeometry.IsEllipticFibration
