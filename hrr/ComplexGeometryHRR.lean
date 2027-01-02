module

public import ComplexGeometryHRR.NumericalHRR
public import ComplexGeometryHRR.NoetherFormula
public import ComplexGeometryHRR.SurfaceTorsionRows
public import ComplexGeometryHRR.LineConvention
public import ComplexGeometryHRR.SurfaceOrientationComparison
public import ComplexGeometryHRR.ThreefoldRiemannRoch
public import ComplexGeometryHRR.ThreefoldLine
public import ComplexGeometryHRR.ThreefoldTangent
public import ComplexGeometryHRR.Threefold
public import ComplexGeometryHRR.TopChernNumber
public import ComplexGeometryHRR.OrientationSignValues
public import ComplexGeometryHRR.CurveLineIntegral
public import ComplexGeometryHRR.SheafChernCoordinates
public import ComplexGeometryHRR.ChernWeil.LineClass
public import ComplexGeometryHRR.ChernWeil.ChernType
public import ComplexGeometryHRR.ChernWeil.DeterminantForm

/-!
# Numerical Riemann–Roch for compact complex manifolds

* `ComplexGeometry.hirzebruchRiemannRoch` computes the holomorphic Euler characteristic
  of a locally free sheaf of fixed finite rank. The characteristic number uses complex
  coordinates with consecutive real and imaginary parts.
* `ComplexGeometry.noether_formula` expresses the surface formula using the canonical
  self-intersection and the topological Euler characteristic.
* `IndexInterop.topChernNumber_eq_eulerChar` identifies the integral of the top Chern class of the
  tangent bundle with the topological Euler characteristic in every dimension.
* `ComplexGeometry.IsK3Surface.eulerChar_eq_twentyFour` and
  `ComplexGeometry.IsEnriquesSurface.eulerChar_eq_twelve` give two applications.
* On threefolds `IndexInterop.structureEulerChar_threefold`, `threefold_riemannRoch_sheaf`,
  `threefold_riemannRoch_line` and `threefold_riemannRoch_twistedTangent`, in the same namespace,
  give formulas in Chern numbers for the structure sheaf, a locally free sheaf, a line bundle and
  the twisted tangent sheaf. Each formula requires a proof that the model has complex dimension three.
* On a compact Hausdorff manifold, `IndexInterop.ChernWeil.deRhamSingular_connectionChernForm`
  identifies the classes of the positive-degree Chern forms of a smooth complex linear connection
  with the complex images of the integral Chern classes. The forms are the parts of
  `det (1 + i/2π Ω)`, by `IndexInterop.ChernWeil.det_curvature_eq_connectionChernForm`.
* `IndexInterop.ChernWeil.period_weight_form` expresses the periods of the curvature form of a metric
  on a holomorphic line bundle by its first Chern class.
* On a compact connected complex manifold
  `IndexInterop.ChernWeil.exists_firstChern_iff_mem_hodgePiece` characterizes the first
  Chern classes of holomorphic line bundles as the integral classes of type `(1, 1)`.
-/
