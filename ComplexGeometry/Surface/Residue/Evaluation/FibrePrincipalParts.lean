module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreLineVanishing
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Germ

/-!
# Generation by principal parts from vanishing on one Cartier fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E : Type} {ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : L.sections}
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p)

namespace IsDefiningSection

variable [T2Space M] (b : B)
  (hc : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  (hv : Subsingleton (moduleCohomology (divisorModule (fibreDivisorSection hp b) L) 1))

attribute [local instance] preservesFiniteLimits_holomorphicPushforward

omit [T2Space M] [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] in
theorem surjective_stalk_principalPartsBoundary
    (hz : Subsingleton (moduleStalk (higherDirectImage hp L.moduleSheaf 1) b)) :
    Surjective (moduleStalkMap b (principalPartsBoundary hj hs e he hd hp)) := by
  let h := hs.shortExact_principalPartsSequence hj e he hd
  have ha := exact_moduleStalkMap b
    (ShortComplex.mk _ _ (rightDerivedBoundary_comp_map h (holomorphicPushforward hp)))
    (rightDerivedBoundary_exact_map h (holomorphicPushforward hp))
  exact fun v ↦ (ha v).mp (hz.elim _ _)

include hpr hc hv

/-- Generation by sections of the fixed horizontal divisor over a neighbourhood
of each point near the chosen base point. -/
theorem eventually_surjective_principalPartsBoundary :
    ∀ᶠ y in 𝓝 b, Surjective (moduleStalkMap y (principalPartsBoundary hj hs e he hd hp)) := by
  filter_upwards [eventually_subsingleton_imageStalk_of_subsingleton_fibreLine
    hp b L hc hpr 1 hv] with y hy
  exact surjective_stalk_principalPartsBoundary hj hs e he hd hp y hy

theorem exists_principalParts_of_fibre_vanishing
    (u : moduleStalk (holomorphicFirstDirectImage hp) b) :
    ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fibreTube (hp.comp hj).continuous U)),
      moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) (moduleGerm _ hb v) = u := by
  have h := eventually_surjective_principalPartsBoundary hj hs e he hd hp hpr b hc hv
  obtain ⟨v,hv'⟩ := h.self_of_nhds u
  obtain ⟨U,_,hb,t,rfl⟩ := exists_moduleGerm v (show b ∈ (⊤ : Opens B) from Set.mem_univ _)
  exact ⟨U,hb,t,hv'⟩

end IsDefiningSection

end LineCocycle

end ComplexGeometry
