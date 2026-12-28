module

public import ComplexGeometry.Topology.FibreBundle.Exact.ProductIntegralHomology
public import ComplexGeometry.Fibration.Tube.Disc.RestrictedFibrePath
public import ComplexGeometry.Fibration.Tube.Disc.RestrictedFibreFinite
public import ComplexGeometry.Fibration.LocalProduct.RegularProducts

/-!
# Finite generation of first homology over a connected open set of regular values
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} [SecondCountableTopology U] [PathConnectedSpace U]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
  (a : U) (hc : IsPreconnected (p ⁻¹' {a.val}))

include hpr hs hd hc in
set_option backward.isDefEq.respectTransparency false in
theorem moduleFinite_firstHomology_regularTube [Module.Finite ℤ (FirstHomology U)] :
    Module.Finite ℤ (FirstHomology (fibreTube hp.continuous U)) := by
  have ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x) := by
    intro x hx
    apply hd x
    rw [hx]
    exact a.property
  let q := (⟨p, hp.continuous⟩ : C(X, B)).restrictPreimage U
  let : PathConnectedSpace ↥(q ⁻¹' {a}) := by
    change PathConnectedSpace ↥(tubeProjection hp.continuous U ⁻¹' {a})
    exact pathConnectedSpace_restrictedFibre hp a (hs a.val) ha hc
  let : Module.Finite ℤ (FirstHomology ↥(q ⁻¹' {a})) := by
    change Module.Finite ℤ (FirstHomology ↥(tubeProjection hp.continuous U ⁻¹' {a}))
    exact moduleFinite_firstHomology_restrictedFibre hp hpr a (hs a.val) ha
  exact (hasLocalProducts_tube hp hpr hs hd).moduleFinite_firstHomology a

end ComplexGeometry
