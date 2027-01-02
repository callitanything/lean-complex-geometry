module

import ComplexGeometry.Torus.SubmersionEuler
import ComplexGeometry.Manifold.Covering.EulerVanishing
public import ComplexGeometry.Surface.Kodaira.Basic
import ComplexGeometry.Manifold.FiberBundle.BundleSubmersion
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import Mathlib.RingTheory.PicardGroup

/-!
# Euler vanishing for elliptic bundles and their unramified quotients
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]

theorem HasEllipticBundle.eulerChar_eq_zero (h : HasEllipticBundle E X)
    (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 := by
  obtain ⟨B,F,_,_,_,_,p,hp⟩ := h
  exact eulerChar_eq_zero_of_submersion_to_quotient d B hp.1 hp.surjective_mfderiv

theorem IsBiellipticSurface.eulerChar_eq_zero (h : IsBiellipticSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  h.2.2.eulerChar_eq_zero h.1.dimension

theorem IsPrimaryKodairaSurface.eulerChar_eq_zero (h : IsPrimaryKodairaSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  h.2.2.eulerChar_eq_zero h.1.dimension

theorem IsSecondaryKodairaSurface.eulerChar_eq_zero (h : IsSecondaryKodairaSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 := by
  obtain ⟨hX,_,Y,_,_,hy,p,hp,_⟩ := h
  have := hX.connected
  have := hy.1.manifold
  have := hy.1.compact
  have := hy.1.hausdorff
  have := hy.1.connected
  exact (eulerChar_eq_zero_iff_of_localDiffeomorph hp).mp hy.eulerChar_eq_zero

theorem IsKodairaSurface.eulerChar_eq_zero (h : IsKodairaSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  h.elim IsPrimaryKodairaSurface.eulerChar_eq_zero IsSecondaryKodairaSurface.eulerChar_eq_zero

end ComplexGeometry
