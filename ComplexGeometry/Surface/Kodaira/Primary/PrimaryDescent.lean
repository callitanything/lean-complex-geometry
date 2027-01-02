module

import ComplexGeometry.Surface.Kodaira.Betti
import ComplexGeometry.Surface.Kodaira.Group.Periods
import ComplexGeometry.Surface.Kodaira.Primary.PrimaryCriterion
import ComplexGeometry.Surface.Kodaira.Shear.ShearedBundle
public import ComplexGeometry.Surface.Kodaira.Group.Character
import ComplexGeometry.Surface.EllipticBundle.Betti
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Topology.Covering.Components.FundamentalIndex
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Descent through an unramified primary Kodaira cover

The quotient is again primary precisely in the case of trivial
canonical bundle. In the other cases its first Betti number is one.
-/

public section

open Function Filter Set Module
open scoped Manifold ContDiff Topology commutatorElement

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ F]
  {f : X → EllipticQuotient B} (t : EllipticCoordinates E B F f)
  {π : X → Y}

namespace IsPrimaryKodairaCover

variable [T2Space X] [T2Space Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [IsZLattice ℝ B]
  (h : IsPrimaryKodairaCover E π)

include h

theorem bundle_of_trivial (hc : h.baseCharacter t = 1) : HasEllipticBundle E Y := by
  have ht := h.translatesBase_of_trivial t hc
  obtain ⟨_, _⟩ := h.horizontalPeriods_lattice t ht
  obtain ⟨_, _⟩ := h.fiberPeriods_lattice t ht
  have hE := h.primary.1.dimension
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [finrank_prod, hE])
  let j := e.toContinuousLinearEquiv
  have hq := h.quotient t
  apply hasEllipticBundle_of_sheared_periods (horizontalPeriods (π ∘ t.proj))
    (fiberPeriods (π ∘ t.proj)) hq.surjective j _ (ht.sub_mem_horizontalPeriods hq)
    (fun _ hv ↦ hv) (ht.vertical_eq_iff hq)
  intro u
  obtain ⟨b, hb⟩ := t.exists_shear_near_fiber j u
  refine ⟨b, ?_⟩
  filter_upwards [hb] with z hz
  intro w
  filter_upwards [hz w] with x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.comp _ _ (h.localDiffeomorph _)⟩

omit [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ Y] in
theorem noncommutative (y : Y) : ¬IsMulCommutative (FundamentalGroup Y y) := by
  obtain ⟨x, hx⟩ := h.surjective y
  have hi := injective_fundamentalGroup_map h.finiteCovering.1 hx
  intro hcomm
  apply (h.primary.nilpotent_noncommutative x).2
  exact ⟨⟨fun a b ↦ hi (by rw [map_mul, map_mul, mul_comm'])⟩⟩

omit [T2Space X] in
theorem surface : IsCompactComplexSurface E Y :=
  ⟨inferInstance, inferInstance, h.compactSpace, h.connectedSpace, h.primary.1.dimension⟩

omit [T2Space X] in
theorem isPrimaryKodairaSurface_iff : IsPrimaryKodairaSurface E Y ↔ canonicalOrder E Y = 1 := by
  refine ⟨IsPrimaryKodairaSurface.canonicalOrder_eq_one, fun ho ↦ ?_⟩
  have := h.primary.1.hausdorff
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h.primary.2.2
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  have hc : h.baseCharacter t = 1 := orderOf_eq_one_iff.mp ((h.canonicalOrder_eq t).symm.trans ho)
  have hb := h.bundle_of_trivial t hc
  exact (hb.isPrimaryKodairaSurface_iff h.surface ((π ∘ t.proj) 0)).mpr
    ⟨ho, h.noncommutative _⟩

omit [T2Space X] in
theorem firstBettiNumber_of_not_primary (hn : ¬IsPrimaryKodairaSurface E Y) :
    firstBettiNumber Y = 1 := by
  have := h.primary.1.hausdorff
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h.primary.2.2
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  apply h.firstBettiNumber_of_baseCharacter_ne_one t
  intro hc
  apply hn
  rw [h.isPrimaryKodairaSurface_iff, h.canonicalOrder_eq t, hc, orderOf_one]

omit [T2Space X] in
theorem canonicalOrder_of_not_primary (hn : ¬IsPrimaryKodairaSurface E Y) :
    canonicalOrder E Y = 2 ∨ canonicalOrder E Y = 3 ∨
      canonicalOrder E Y = 4 ∨ canonicalOrder E Y = 6 := by
  have := h.primary.1.hausdorff
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h.primary.2.2
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  have ho := h.baseCharacter_order t
  rw [← h.canonicalOrder_eq t] at ho
  exact ho.resolve_left (mt h.isPrimaryKodairaSurface_iff.mpr hn)

end IsPrimaryKodairaCover

end ComplexGeometry
