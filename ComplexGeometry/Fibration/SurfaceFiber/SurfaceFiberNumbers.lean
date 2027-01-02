module

import ComplexGeometry.Surface.Fibration.Divisor.FiberEulerNumber
import ComplexGeometry.Fibration.SurfaceFiber.MinimalFiber
public import ComplexGeometry.Topology.Betti.Euler
public import ComplexGeometry.Fibration.Canonical.Restriction.RegularChern
public import ComplexGeometry.Surface.Exceptional.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import ComplexGeometry.LineBundle.Euler.EulerVanishing

/-!
# Regular surface fibers when the total space has second Betti number zero

All invariants refer to the same subspace of the threefold, with a specified
two-dimensional model for its regular fibers.
-/

public section

open TauCeti Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

/-- The four vanishing and minimality properties of a complex surface, with its chosen model.
The model and surface are in `Type` as in the tangent Euler-class comparison. -/
structure RegularFiberSurfaceInvariants (F Z : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace Z] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ∞ Z] [T2Space Z] [ParacompactSpace Z]
    (hF : finrank ℂ F = 2) : Prop where
  /-- The surface contains no exceptional curve of the first kind. -/
  minimal : IsMinimalSurface F Z
  /-- The rational first Chern class of the canonical line vanishes. -/
  canonicalFirstChern : (canonicalLine F Z).rationalFirstChern = 0
  /-- The Euler class of the complex tangent bundle vanishes. -/
  tangentEuler : complexEulerClass F (TangentSpace 𝓘(ℂ, F) : Z → Type) (r := 1) hF = 0
  /-- The alternating Betti-number Euler characteristic vanishes. -/
  topologicalEuler : topologicalEulerChar Z = 0

section SurfaceAtlas

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

/-- The atlas on a regular fiber of a three-dimensional complex manifold over a curve, using a
specified two-dimensional fiber model. The models and spaces are universe-polymorphic. The fiber
may be empty. -/
@[expose] noncomputable def regularSurfaceFiberAtlas (hD : finrank ℂ E = 3) (hF : finrank ℂ F = 2)
    {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    EmbeddedAtlas F E (p ⁻¹' {b}) := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hD
  let : FiniteDimensional ℂ F := Module.finite_of_finrank_eq_succ hF
  exact regularFiberAtlasOfFinrank (F := F) (by simp [hD, hF]) hp b hy

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- The surface-fiber atlas is the general dimension-based atlas with a two-dimensional model. -/
theorem regularSurfaceFiberAtlas_eq (hD : finrank ℂ E = 3) (hF : finrank ℂ F = 2)
    {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    regularSurfaceFiberAtlas hD hF hp b hy =
      regularFiberAtlasOfFinrank (F := F) (by simp [hD, hF]) hp b hy := rfl

end SurfaceAtlas

variable {E F M : Type} {B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [T1Space B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

/-- For a holomorphic map from a compact Hausdorff complex manifold of dimension $r + 2$
with second Betti number zero to a complex curve with closed points, the topological Euler
characteristic of every regular fiber is zero. The model and total space are in `Type` as
in the characteristic-class comparison. -/
theorem regularFiber_topologicalEulerChar_eq_zero {r : ℕ} (hd : finrank ℂ E = r + 2)
    {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hb : bettiNumber M 2 = 0) : topologicalEulerChar ↥(p ⁻¹' {b}) = 0 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ
    (by omega : finrank ℂ E = (r + 1) + 1)
  let := regularFiber_finiteCWType hp b hy (fiberModelEquiv hd)
  rw [topologicalEulerChar_eq_eulerChar]
  exact regularFiber_eulerChar_eq_zero_of_bettiNumber_eq_zero hp b hy hd hb

/-- For a holomorphic map from a compact Hausdorff complex threefold with vanishing second
Betti number to a complex curve with closed points, every regular fiber is minimal and its
two characteristic classes and topological Euler characteristic vanish.
The complex structure uses the specified two-dimensional fiber model.
The model and total space are in `Type` to match the characteristic-class comparison. -/
theorem regularFiber_surface_invariants (hD : finrank ℂ E = 3) (hF : finrank ℂ F = 2)
    {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hb : bettiNumber M 2 = 0) :
    @RegularFiberSurfaceInvariants F ↥(p ⁻¹' {b}) _ _ (Module.finite_of_finrank_eq_succ hF) _
      (regularSurfaceFiberAtlas hD hF hp b hy).chartedSpace
      (regularSurfaceFiberAtlas hD hF hp b hy).isManifold _
      (paracompactSpace_fiber hp.continuous b) hF := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hD
  let : FiniteDimensional ℂ F := Module.finite_of_finrank_eq_succ hF
  let e : E ≃ₗ[ℂ] F × ℂ := LinearEquiv.ofFinrankEq E (F × ℂ) (by simp [hD, hF, finrank_prod])
  let A := regularSurfaceFiberAtlas hD hF hp b hy
  let := A.chartedSpace
  let := A.isManifold
  let := paracompactSpace_fiber hp.continuous b
  refine ⟨regularFiber_isMinimal_of_bettiNumber_eq_zero e hp b hy hF hb,
    regularFiber_rationalFirstChern_of_bettiNumber_eq_zero e hp b hy hb,
    regularFiber_tangentEuler_eq_zero_of_bettiNumber_eq_zero (r := 1) hF e hp b hy hb,
    ?_⟩
  exact regularFiber_topologicalEulerChar_eq_zero hD hp b hy hb


end ComplexGeometry
