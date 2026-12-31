module

public import ComplexGeometry.LineBundle.Root.Action
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
public import ComplexGeometry.Topology.FiberBundle.Transport.Monodromy

/-!
# Finite covering of roots with its full group action
-/

@[expose] public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [T2Space M]

theorem isCoveringMap_base : IsCoveringMap (base (s := s) (hn := hn) (hs := hs)) := by
  exact isCoveringMap_of_constant_card isLocalHomeomorph_base hn card_fiber

theorem isProperMap_base : IsProperMap (base (s := s) (hn := hn) (hs := hs)) := by
  exact isProperMap_of_constant_card isLocalHomeomorph_base hn card_fiber

instance instCompactSpace [CompactSpace M] : CompactSpace (L.Root s hn hs) := by
  exact compactSpace_of_constant_card isLocalHomeomorph_base hn card_fiber

theorem isQuotientCoveringMap_base :
    IsQuotientCoveringMap (base (s := s) (hn := hn) (hs := hs)) (rootsOfUnity n ℂ) := by
  have hfree : IsCancelSMul (rootsOfUnity n ℂ) (L.Root s hn hs) :=
    { right_cancel' := fun _ _ r h ↦ smul_injective r h }
  apply (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
  refine ⟨isCoveringMap_base, surjective_base, inferInstance, hfree, ?_⟩
  intro x y
  rw [MulAction.mem_orbit_iff]
  refine ⟨fun h ↦ (existsUnique_smul h.symm).exists, ?_⟩
  rintro ⟨g, rfl⟩
  exact base_smul g y

end ComplexGeometry.LineCocycle.Root
