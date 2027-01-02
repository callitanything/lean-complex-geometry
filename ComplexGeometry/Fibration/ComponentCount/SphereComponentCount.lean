module

import ComplexGeometry.Fibration.ComponentCount.Basic
import ComplexGeometry.Fibration.Plane.PunctureCover
import ComplexGeometry.Fibration.Plane.PuncturedSphere
import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
import ComplexGeometry.Fibration.Plane.PunctureChart

/-!
# Counting the components of the fibers over a finite set on the sphere
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {S : Set RiemannSphere} (hs : S.Finite) (hn : S.Nonempty)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {a : RiemannSphere} (ha : a ∉ S) (hc : IsConnected (p ⁻¹' {a}))
  (hb₁ : firstBettiNumber X = 0) (hb₂ : bettiNumber X 2 = 0)

include hp hs hn hd ha hc hb₁ hb₂

/-- The number of irreducible components of the omitted fibers, counted on their
support, is the puncture contribution plus the dimension of the invariant
cohomology of any remaining fiber. -/
theorem card_analyticComponents_fibers_sphere :
    Nat.card (analyticComponents E (p ⁻¹' S)) = Nat.card S - 1 +
      Module.finrank ℚ (invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
        (U := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩) ⟨a, ha⟩ 1) := by
  let U : Opens RiemannSphere := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩
  let a' : U := ⟨a, ha⟩
  obtain ⟨A, hA, hcard, ⟨e⟩⟩ := RiemannSphere.exists_punctured_plane hs hn
  let : SecondCountableTopology U := e.secondCountableTopology
  obtain ⟨D⟩ := nonempty_planeCover_sphere hs hn a'
  have hd' : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := hd
  have hdis : IsDiscrete (U : Set RiemannSphere)ᶜ := by
    change IsDiscrete (Sᶜ)ᶜ
    simpa using hs.isDiscrete
  have hh := card_analyticComponents_eq_add_invariant hp hd' hc D hb₁ hb₂ hdis
  have hb : firstBettiNumber U = ((Nat.card S - 1 : ℕ) : ℕ∞) :=
    firstBettiNumber_punctured_sphere hs hn
  rw [hb, ← ENat.natCast_add] at hh
  have hh' : (Nat.card (analyticComponents E (p ⁻¹' S)) : ℕ∞) =
      ((Nat.card S - 1 + Module.finrank ℚ
        (invariantFiberClasses (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) a' 1) : ℕ) : ℕ∞) := by
    simpa [U] using hh
  exact_mod_cast hh'

end ComplexGeometry
