module
import ComplexGeometry.Fibration.Sphere.Period.RealRestriction
import ComplexGeometry.Curve.Topology.CurveBetti
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass

/-! # Real periods on fibers over a genus-zero curve -/

public noncomputable section
open Function Set TopologicalSpace IsManifold
open CategoryTheory ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open scoped RiemannSphere

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ b, IsPreconnected (p ⁻¹' {b})) (hg : curveGenus B = 0)

include hp hs hc hg in
/-- An integral period with nonzero holomorphic image has nonzero real restriction
to every fiber over a genus-zero base. -/
theorem genusZero_integralPeriod_realRestriction_ne_zero
    (v : Hs (GX (TopCat.of X) ℤ) 1) (hv : integralHolomorphicClass E X 1 v ≠ 0)
    (b : B) :
    BaseMap.pullConstant (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) ℝ 1
      (Sheaf.H.map (coefficient (TopCat.of X) (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 v) ≠ 0 := by
  obtain ⟨e⟩ := (curveGenus_eq_zero_iff_sphere B).mp hg
  have he (c : RiemannSphere) : (e ∘ p) ⁻¹' {c} = p ⁻¹' {e.symm c} := by
    ext x
    change e (p x) = c ↔ p x = e.symm c
    exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
  have hconn : ∀ c, (∀ x, (e ∘ p) x = c →
      Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (e ∘ p) x)) → IsPreconnected ((e ∘ p) ⁻¹' {c}) := by
    intro c _
    rw [he]
    exact hc _
  have ht := integralPeriod_realRestriction_ne_zero_sphere (e.contMDiff.comp hp)
    (e.surjective.comp hs) hconn v hv (e b)
  rw [he, e.symm_apply_apply] at ht
  exact ht
end ComplexGeometry
