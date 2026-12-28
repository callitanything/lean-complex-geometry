module

public import ComplexGeometry.Surface.Inoue.Family.ProductBranch
public import ComplexGeometry.Surface.Inoue.Family.OpenBranch
public import ComplexGeometry.Topology.Map.Connected.CompactConnectedFibres
public import ComplexGeometry.Manifold.Submersion.SubmersionSection
public import ComplexGeometry.Fibration.LocalProduct.Ehresmann
import ComplexGeometry.Manifold.Chart.ChartCovers
import ComplexGeometry.Topology.FibreBundle.Restriction.TubeProper

/-!
# Upper coordinates on proper submersions with Inoue fibres

Use a topological trivialization only to mark the fibre groups. The
holomorphicity of the horizontal coordinate is obtained independently.
-/

public section

open Function Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

variable {E F M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] {π : M → B}
  {e : E ≃ₗ[ℂ] F × ℂ} {hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π}
  {hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x)}

variable [T2Space M] [T2Space B]

namespace HasInoueFibres

variable (h : HasInoueFibres e hp hd)
include h

theorem isProperMap : IsProperMap π := by
  let := ChartedSpace.locallyCompactSpace E M
  apply isProperMap_of_open_compact_connected_fibres hp.continuous
    (isOpenMap_of_surjective_mfderiv e hp hd)
  · intro b
    let := (submersionFibreAtlas e hp hd b).chartedSpace
    exact isCompact_iff_compactSpace.mpr (h b).surface.compact
  · exact h.isConnected

theorem branch_of_sigmaCompact [SigmaCompactSpace M] (x : M) :
    HasInoueBranchAt (submersionFibreAtlas e hp hd) x := by
  obtain ⟨U,hx,u,hu⟩ := exists_tubeProduct hp h.isProperMap h.surjective hd (π x)
  have ht := h.tube U
  have hq := contMDiff_tubeProjection hp U
  have hpr' := isProperMap_tubeProjection hp.continuous h.isProperMap U
  have hd' := fun y : fibreTube hp.continuous U ↦
    surjective_mfderiv_tubeProjection hp y (hd y.val)
  have hh := hasInoueBranchAt_of_product (A := submersionFibreAtlas e hq hd') e hq hpr' hd'
    u hu ht ⟨x,hx⟩
  exact hh.of_tube

theorem branch (x : M) : HasInoueBranchAt (submersionFibreAtlas e hp hd) x := by
  let := ChartedSpace.locallyCompactSpace ℂ B
  obtain ⟨U,_,hx,hc⟩ := exists_secondCountable_open ℂ (show π x ∈ (⊤ : Opens B) from trivial)
  let := U.isOpen.locallyCompactSpace
  have hpr' := isProperMap_tubeProjection hp.continuous h.isProperMap U
  let := sigmaCompactSpace_of_properMap hpr'
  exact ((h.tube U).branch_of_sigmaCompact ⟨x,hx⟩).of_tube

theorem exists_upperAtlas :
    ∃ W : UpperAtlas 𝓘(ℂ,E) M, ∀ i x, x ∈ W.domain i →
      FibrewiseInoue (submersionFibreAtlas e hp hd) (W.w i) x :=
  exists_upperAtlas_of_inoue_branches e hp hd h (h.branch)

end HasInoueFibres

end ComplexGeometry
