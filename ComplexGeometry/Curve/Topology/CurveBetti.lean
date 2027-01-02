module

import ComplexGeometry.Curve.Divisor.DivisorCech
import ComplexGeometry.Curve.Sphere.ChartComparison
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.GenusZero
import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import TauCeti.Geometry.Manifold.Complex.FundamentalClass
import ComplexGeometry.Manifold.Chart.SmallModel
import ComplexGeometry.Topology.Betti.Universe
import ComplexGeometry.Manifold.Hermitian.Hodge
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Curve.Sphere.Basic

/-!
# Betti numbers of compact curves and the genus-zero criterion

The genus uses coherent cohomology and the Betti number uses integral
singular homology. The genus-zero criterion assumes connectedness. The target of the
biholomorphism carries the same two preferred charts as the hyperplane bundle.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped ENat RiemannSphere TauCeti.ComplexManifold

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B]

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] in
/-- The genus defined by coherent cohomology is the dimension of the first cohomology of the
structure sheaf. -/
theorem curveGenus_eq_finrank_holomorphicCohomology :
    curveGenus B = Module.finrank ℂ (holomorphicCohomology ℂ B 1) :=
  (moduleCohomologyEquiv 1 (LineCocycle.trivialModuleIso ℂ B)).finrank_eq

omit [ConnectedSpace B] in
/-- The first Betti number of a compact Hausdorff complex curve is twice the dimension of the first
cohomology of its structure sheaf, which defines its genus. The curve need not be connected. -/
theorem firstBettiNumber_eq_two_mul_curveGenus :
    firstBettiNumber B = ((2 * curveGenus B : ℕ) : ℕ∞) := by
  have hK : ∃ g : HermitianMetric ℂ B, g.IsKahler := by
    obtain ⟨g⟩ := HermitianMetric.nonempty (E := ℂ) (M := B)
    refine ⟨g, ?_⟩
    change TauCeti.mextDerivₗ 𝓘(ℝ, ℂ) 2 g.fundamentalForm = 0
    exact TauCeti.SmoothForm.eq_zero_of_finrank_lt (by norm_num [Complex.finrank_real_complex]) _
  have h := firstBettiNumber_eq_twice_irregularity hK
  have hg := curveGenus_eq_finrank_holomorphicCohomology B
  simpa only [hg] using h

/-- A compact connected Hausdorff complex curve has genus zero exactly when it is
biholomorphic to the Riemann sphere. -/
theorem curveGenus_eq_zero_iff_sphere :
    curveGenus B = 0 ↔ Nonempty (B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ RiemannSphere) := by
  rw [← CurveDivisor.analyticGenus_eq_curveGenus]
  rw [RiemannSphere.sphereCharts_eq_onePoint]
  exact TauCeti.RiemannSurface.analyticGenus_eq_zero_iff_nonempty_diffeomorph_onePoint

private theorem firstBettiNumber_eq_zero_iff_sphere_small :
    firstBettiNumber B = 0 ↔ Nonempty (B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ RiemannSphere) := by
  rw [← curveGenus_eq_zero_iff_sphere, firstBettiNumber_eq_two_mul_curveGenus]
  simp

/-- A compact connected Hausdorff complex curve has first Betti number zero exactly
when it is biholomorphic to the Riemann sphere. The curve may lie in any universe. -/
theorem firstBettiNumber_eq_zero_iff_sphere (B : Type*) [TopologicalSpace B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B]
    [ConnectedSpace B] :
    firstBettiNumber B = 0 ↔ Nonempty (B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ RiemannSphere) := by
  let S : SmallManifoldModel ℂ B ℂ := smallManifoldModel (E := ℂ) (X := B) (F := ℂ) rfl
  let e := S.equiv
  let : CompactSpace S.carrier := S.compactSpace
  let : T2Space S.carrier := S.t2Space
  let : ConnectedSpace S.carrier := S.connectedSpace
  let : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace ℂ B
  let : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  have hb : firstBettiNumber B = firstBettiNumber S.carrier :=
    firstBettiNumber_eq_of_homeomorph_of_pathConnected ⟨e.toHomeomorph.symm⟩
  rw [hb, firstBettiNumber_eq_zero_iff_sphere_small S.carrier]
  constructor
  · rintro ⟨f⟩
    exact ⟨e.symm.trans f⟩
  · rintro ⟨f⟩
    exact ⟨e.trans f⟩

end ComplexGeometry
