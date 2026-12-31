module

public import ComplexGeometry.Fibration.Stein.FiberComponentAtlas
public import ComplexGeometry.Topology.Map.Components.FiberComponentCount
public import ComplexGeometry.Fibration.Curve.CurveSurjection

/-!
# Stein factorization for proper holomorphic maps onto a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open FiberComponentSpace

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] [T2Space X] [ConnectedSpace X] [SecondCountableTopology X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  (d : E ≃ₗ[ℂ] D × ℂ)

include hp hpr hs d in
/-- The first map has connected fibers. The second is proper with finite
fibers, whose cardinalities count the components of the original fibers. -/
theorem exists_stein_factorization_curve :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C) (_ : IsManifold 𝓘(ℂ) ∞ C)
      (_ : T2Space C) (_ : ConnectedSpace C) (_ : Nontrivial C) (q : X → C) (r : C → B),
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r ∧ r ∘ q = p ∧
      Surjective q ∧ Surjective r ∧ IsProperMap q ∧ IsProperMap r ∧
      (∀ c, IsConnected (q ⁻¹' {c})) ∧ (∀ b, (r ⁻¹' {b}).Finite) ∧
      ∀ b, Nat.card ↥(r ⁻¹' {b}) = Nat.card (ConnectedComponents ↥(p ⁻¹' {b})) := by
  have ho := isOpenMap_of_surjective_to_curve hp hs
  obtain ⟨c,hm,hq,hr⟩ := exists_curve_atlas hp hpr ho d
  have hl := locallyConnectedSpace_fiber hp
  have hsurj := surjective_base p hs
  refine ⟨FiberComponentSpace p,inferInstance,c,hm,t2Space hpr hl,inferInstance,
    hsurj.nontrivial,project p,base p,hq,hr,rfl,surjective_project p,hsurj,
    isProperMap_project hpr hl,isProperMap_base hpr,isConnected_fiber_project p,
    fun b ↦ ?_,card_fiber_base p⟩
  have := hl b
  exact finite_fiber_base p b hpr

end ComplexGeometry
