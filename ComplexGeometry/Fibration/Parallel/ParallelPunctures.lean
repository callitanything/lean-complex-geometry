module

public import ComplexGeometry.Fibration.Plane.PuncturePaths
public import ComplexGeometry.Fibration.LocalProduct.RegularProducts
public import ComplexGeometry.Topology.FiberBundle.Invariant.InvariantRestriction
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelRestriction

/-!
# Parallel cohomology classes across extra punctures of a curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [PreconnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p)
  {U V : Opens B} [SecondCountableTopology U] [SecondCountableTopology V]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hu : IsDiscrete (U : Set B)ᶜ) (hv : IsDiscrete (V : Set B)ᶜ)
  (hle : V ≤ U)

include hp hpr hs hd hu hv hle

/-- Removing extra regular values does not change the space of parallel families. -/
theorem bijective_restrictParallel_of_discrete_compl (hn : (V : Set B).Nonempty) (n : ℕ) :
    Bijective (restrictParallel (⟨p, hp.continuous⟩ : C(X, B)) hle n) := by
  obtain ⟨b, hb⟩ := hn
  let a : V := ⟨b, hb⟩
  have hU : (U : Set B).Nonempty := ⟨b, hle hb⟩
  let : PathConnectedSpace U := pathConnectedSpace_open_of_discrete_compl hu hU
  let : PathConnectedSpace V := pathConnectedSpace_open_of_discrete_compl hv ⟨b, hb⟩
  let p₀ : C(X, B) := ⟨p, hp.continuous⟩
  let H := hasLocalProducts_tube hp hpr hs hd
  let K := hasLocalProducts_tube hp hpr hs (fun x hx ↦ hd x (hle hx))
  have hk (a : U) : IsCompact (p₀ ⁻¹' {a.val}) :=
    hpr.isCompact_preimage isCompact_singleton
  have he := H.invariantFiberClasses_eq_of_paths hle a
    (fun γ ↦ exists_path_in_open_of_discrete_compl hle hv a a γ) n
  exact bijective_restrictParallel H K hk hle a he

end ComplexGeometry
