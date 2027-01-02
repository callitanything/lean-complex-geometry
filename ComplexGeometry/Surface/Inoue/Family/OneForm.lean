module

public import ComplexGeometry.Manifold.UpperHalfPlane.UpperLogForm
import ComplexGeometry.Manifold.OneForm.Cohomology.FirstDeRhamMap
public import ComplexGeometry.Surface.Inoue.Family.InoueOverOpen
import ComplexGeometry.Manifold.OneForm.Cohomology.OneFormCocycle
import ComplexGeometry.Manifold.OneForm.Integral.OneFormNaturality
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction

/-!
# The logarithmic one-form of a family of Inoue surfaces

Use the actual level sets with their regular fiber atlas. The logarithmic
form is not exact on any of the selected fibers.
-/

@[expose] public noncomputable section

open Function Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

variable {E F M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [TopologicalSpace B] [T2Space B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] {π : M → B}
  {e : E ≃ₗ[ℂ] F × ℂ} {hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π}
  {V : Opens B} (h : HasInoueFibersOn e hp V)

namespace HasInoueFibersOn

include h

theorem exists_upperAtlas_logForm [PathConnectedSpace (fiberTube hp.continuous V)] :
    ∃ W : UpperAtlas 𝓘(ℂ,E) (fiberTube hp.continuous V), W.logForm.Closed ∧
      ∀ b : V, letI := (regularFiberAtlas e hp b.val (h.regular _ b.property)).chartedSpace
        (W.logForm.pullback F (fiberToTube hp b)).Closed ∧
        ¬ (W.logForm.pullback F (fiberToTube hp b)).Exact := by
  obtain ⟨W,hW⟩ := h.exists_upperAtlas_positive
  refine ⟨W,W.closed_logForm,fun b ↦ ?_⟩
  let A := regularFiberAtlas e hp b.val (h.regular _ b.property)
  let := A.chartedSpace
  let := A.isManifold
  let := isManifold_real F (π ⁻¹' {b.val})
  let := isManifold_real E (fiberTube hp.continuous V)
  let := ChartedSpace.locallyPathConnectedSpace F (π ⁻¹' {b.val})
  let := (h.inoue _ b.property).surface.connected
  let : PathConnectedSpace (π ⁻¹' {b.val}) := PathConnectedSpace.of_locallyPathConnectedSpace
  have hi := contMDiff_real (contMDiff_fiberToTube hp b A.contMDiff_val)
  refine ⟨W.closed_logForm.pullback hi,fun he ↦ ?_⟩
  have hz := (W.isPeriod_logForm.pullback hi).unique he.isPeriod_zero
  obtain ⟨a,ha⟩ := hW b
  exact ha.ne' (DFunLike.congr_fun hz a)

end HasInoueFibersOn

end ComplexGeometry
