module

public import ComplexGeometry.Topology.FibreBundle.Invariant.InvariantTransport

/-!
# Restriction of monodromy invariants across extra punctures
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace RationalCohomology

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {p : C(X, B)} {U : Opens B} {n : ℕ}

namespace HasLocalProducts

variable (h : HasLocalProducts (p.restrictPreimage U))

include h

/-- Lift a homotopy of paths inside an open set, keeping both endpoint maps
on the original fibres. -/
theorem exists_transport_on_homotopic {a b : U} {γ δ : Path a b}
    (hγ : γ.Homotopic δ) (T : FibrePathLift p (γ.map continuous_subtypeVal)) :
    ∃ S : FibrePathLift p (δ.map continuous_subtypeVal), S.last = T.last := by
  obtain ⟨T₀, ht⟩ := T.exists_in_tube
  obtain ⟨S₀, hs⟩ := h.exists_fibrePathLift_of_homotopic hγ T₀
  obtain ⟨S, he⟩ := S₀.exists_from_tube
  refine ⟨S, ?_⟩
  apply ContinuousMap.ext
  intro x
  apply (tubeFibreHomeomorph p.continuous b).injective
  have he' := DFunLike.congr_fun he x
  have ht' := DFunLike.congr_fun ht x
  rw [hs] at he'
  exact he'.symm.trans ht'

/-- Extra punctures preserve the invariant subspace when every loop can be
moved off them relative to its endpoints. -/
theorem invariantFibreClasses_eq_of_paths {V : Opens B} (hv : V ≤ U) (a : V)
    (hl : ∀ γ : Path (Set.inclusion hv a) (Set.inclusion hv a),
      ∃ δ : Path a a, γ.Homotopic (δ.map (continuous_inclusion hv))) (n : ℕ) :
    invariantFibreClasses p (Set.inclusion hv a) n = invariantFibreClasses p a n := by
  ext α
  rw [mem_invariantFibreClasses_iff, mem_invariantFibreClasses_iff]
  constructor
  · intro H δ T
    exact H (δ.map (continuous_inclusion hv)) T
  · intro H γ T
    obtain ⟨δ, hδ⟩ := hl γ
    obtain ⟨S, hs⟩ := h.exists_transport_on_homotopic hδ T
    have hh := H δ S
    have eq := congrArg (fun f ↦ pullback f n α) hs
    exact eq.symm.trans hh

end HasLocalProducts

end ComplexGeometry
