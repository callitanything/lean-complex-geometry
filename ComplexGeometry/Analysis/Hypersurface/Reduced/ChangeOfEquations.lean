module

public import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedEquations
import ComplexGeometry.Algebra.Polynomial.MarkedFactors
import ComplexGeometry.Analysis.Hypersurface.Reduced.LocalGermEquiv

/-!
# Transport of simultaneous reduced factorizations

Both analytic inputs and every local equation are pulled back. It suffices
that the maps are local inverses in neighbourhoods of the given points.
-/

public section

open Filter SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype J]
  {x : E} {y : F} {φ : E → F} {ψ : F → E}
  {f g : F → ℂ} {s : J → F → ℂ} {m a : J → ℕ}

theorem ReducedEquationsAt.comp (h : ReducedEquationsAt f g s m a y)
    (hφ : AnalyticAt ℂ φ x) (hψ : AnalyticAt ℂ ψ y) (hxy : φ x = y)
    (hl : ∀ᶠ z in 𝓝 x, ψ (φ z) = z) (hr : ∀ᶠ z in 𝓝 y, φ (ψ z) = z) :
    ReducedEquationsAt (f ∘ φ) (g ∘ φ) (fun i ↦ s i ∘ φ) m a x := by
  obtain ⟨e, he⟩ := exists_localGermEquiv hφ hψ hxy hl hr
  refine ⟨h.first.comp_of_eq hφ hxy, h.second.comp_of_eq hφ hxy,
    fun i ↦ (h.equations i).comp_of_eq hφ hxy, ?_⟩
  have H := h.factors.map e.toMulEquiv
  change IsReducedPair (e (ofAnalyticAt f h.first)) (e (ofAnalyticAt g h.second))
    (fun i ↦ e (ofAnalyticAt (s i) (h.equations i))) m a at H
  simpa only [he] using H

theorem ReducedEquationsAt.congr {f' g' : F → ℂ} {s' : J → F → ℂ}
    (h : ReducedEquationsAt f g s m a y)
    (hf : f =ᶠ[𝓝 y] f') (hg : g =ᶠ[𝓝 y] g') (hs : ∀ i, s i =ᶠ[𝓝 y] s' i) :
    ReducedEquationsAt f' g' s' m a y := by
  let hf' := h.first.congr hf
  let hg' := h.second.congr hg
  let hs' : ∀ i, AnalyticAt ℂ (s' i) y := fun i ↦ (h.equations i).congr (hs i)
  refine ⟨hf', hg', hs', ?_⟩
  have hfe : ofAnalyticAt f h.first = ofAnalyticAt f' hf' := ofAnalyticAt_eq_iff.mpr hf
  have hge : ofAnalyticAt g h.second = ofAnalyticAt g' hg' := ofAnalyticAt_eq_iff.mpr hg
  have hse (i : J) : ofAnalyticAt (s i) (h.equations i) = ofAnalyticAt (s' i) (hs' i) :=
    ofAnalyticAt_eq_iff.mpr (hs i)
  simpa only [← hfe, ← hge, ← hse] using h.factors

end ComplexGeometry
