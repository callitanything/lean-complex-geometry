module

public import ComplexGeometry.Fibration.Parallel.RationalFirstEdge
import ComplexGeometry.Fibration.Plane.PunctureCover
import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Curve.Sphere.Charts
import ComplexGeometry.Fibration.Plane.PunctureChart
import Mathlib.Algebra.CharZero.Infinite

/-!
# Surjectivity of the rational edge map over a punctured sphere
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
  {S : Set RiemannSphere} (hs : S.Finite)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hsurj : Surjective p)

include hd hsurj

omit [ConnectedSpace X] in
theorem surjective_rationalFirstEdge_sphere (hn : S.Nonempty) :
    letI := FiniteDimensional.proper ℂ E
    letI := ChartedSpace.secondCountable_of_sigmaCompact E X
    Surjective (rationalFirstEdge hp (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere)) := by
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let U : Opens RiemannSphere := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩
  obtain ⟨A, hA, _, ⟨eU⟩⟩ := RiemannSphere.exists_punctured_plane hs hn
  obtain ⟨z, hz⟩ := hA.exists_notMem
  let a : U := eU.symm ⟨z, hz⟩
  let : SecondCountableTopology U := eU.secondCountableTopology
  obtain ⟨D⟩ := nonempty_planeCover_sphere hs hn a
  exact surjective_rationalFirstEdge_of_planeCover hp hp.continuous.isProperMap hsurj hd D

end ComplexGeometry
