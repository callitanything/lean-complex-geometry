module

import ComplexGeometry.LineBundle.Pullback.TwistedField
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.Manifold.Covering.EulerVanishing
import ComplexGeometry.Manifold.VectorField.EulerVanishing
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.LineBundle.Root.Local

/-!
# Euler vanishing for a surface with a nowhere vanishing torsion-twisted field
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [PreconnectedSpace X] [Nonempty X]
  {ι : Type} (L : LineCocycle E X ι) (V : ι → X → E)

/-- A positive power suffices. The space of roots of the frame may be disconnected. -/
theorem eulerChar_eq_zero_of_twisted_field (d : finrank ℂ E = 2) (ht : L.IsTorsion)
    (hV : ∀ i x, x ∈ L.domain i → IsHolomorphicVectorFieldAt (V i) x)
    (hg : ∀ i j x, x ∈ L.domain i → x ∈ L.domain j →
      V j x = (L.factor i j x)⁻¹ • V i x)
    (hn : ∀ i x, x ∈ L.domain i → V i x ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 := by
  obtain ⟨n,hpos,s,hs⟩ := ht
  have hq := Root.isLocalDiffeomorph_base (s := s) (hn := hpos) (hs := hs)
  obtain ⟨W,hW,hne⟩ := L.exists_field_of_trivial_pullback V hq
    Root.isTrivial_pullback hV hg hn
  exact (eulerChar_eq_zero_iff_of_localDiffeomorph hq).mp
    (eulerChar_eq_zero_of_field d (fun y ↦ (hW y).continuousAt) hne)

end ComplexGeometry.LineCocycle
