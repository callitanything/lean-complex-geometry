module

public import ComplexGeometryHRR.NumericalHRR
public import ComplexGeometryHRR.NoetherFormula
public import ComplexGeometryHRR.SurfaceTorsionRows
public import ComplexGeometryHRR.LineConvention
public import ComplexGeometryHRR.SurfaceOrientationComparison

/-!
# Numerical Riemann–Roch for compact complex manifolds

* `ComplexGeometry.hirzebruchRiemannRoch` computes the holomorphic Euler characteristic
  of a locally free sheaf of fixed finite rank. The characteristic number uses complex
  coordinates with consecutive real and imaginary parts.
* `ComplexGeometry.noether_formula` expresses the surface formula using the canonical
  self-intersection and the topological Euler characteristic.
* `ComplexGeometry.IsK3Surface.eulerChar_eq_twentyFour` and
  `ComplexGeometry.IsEnriquesSurface.eulerChar_eq_twelve` give two applications.
-/
