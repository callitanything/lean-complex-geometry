module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Complex

/-!
# Holomorphic coordinates for the canonical line bundle

A section is a smooth section over the complex numbers of the top alternating cotangent
bundle. Its local coefficient is defined by evaluation in a chart, using one fixed basis
of the model vector space. The sign convention for change of frame matters for both
canonical and anticanonical powers.
-/

@[expose] public noncomputable section

open Bundle Module Set TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The model for the fibre of the holomorphic canonical line bundle. -/
abbrev TopForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  E [⋀^Fin (finrank ℂ E)]→L[ℂ] ℂ

/-- Global holomorphic sections of the canonical bundle. -/
abbrev CanonicalSection (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :=
  Cₛ^∞⟮𝓘(ℂ, E); TopForm E, CanonicalBundle 𝓘(ℂ, E) M⟯

namespace CanonicalSection

variable (b : Basis (Fin (finrank ℂ E)) ℂ E) (s : CanonicalSection E M) (p : M)

/-- The coefficient in the top form of the chart at `p`. Only values in that chart are used. -/
def coeff (x : M) : ℂ :=
  (trivializationAt (TopForm E) (CanonicalBundle 𝓘(ℂ, E) M) p ⟨x, s x⟩).2 b

/-- The coordinate coefficient is holomorphic on the chart. -/
theorem contMDiffOn_coeff :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (coeff b s p) (chartAt E p).source := by
  have hs : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, TopForm E) ∞
      (fun x ↦ (trivializationAt (TopForm E) (CanonicalBundle 𝓘(ℂ, E) M) p ⟨x, s x⟩).2)
      (chartAt E p).source := by
    rw [← (trivializationAt (TopForm E) (CanonicalBundle 𝓘(ℂ, E) M) p).contMDiffOn_section_iff
      (chartAt E p).open_source (by simp)]
    exact s.contMDiff.contMDiffOn
  exact hs.continuousAlternatingMap_apply (fun _ => contMDiffOn_const)

/-- The coefficient recovers the form in the nowhere vanishing coordinate frame. -/
theorem eq_coeff_smul {x : M} (hx : x ∈ (chartAt E p).source) :
    s x = coeff b s p x • CanonicalBundle.coordForm 𝓘(ℂ, E) p b x := by
  exact CanonicalBundle.eq_smul_coordForm hx (s x)

/-- The coefficient and the section have the same zero set on the chart. -/
theorem coeff_eq_zero_iff {x : M} (hx : x ∈ (chartAt E p).source) :
    coeff b s p x = 0 ↔ s x = 0 := by
  constructor
  · intro h
    rw [eq_coeff_smul b s p hx, h]
    exact zero_smul ℂ (CanonicalBundle.coordForm 𝓘(ℂ, E) p b x)
  · intro h
    rw [eq_coeff_smul b s p hx] at h
    exact (smul_eq_zero.mp h).resolve_right
      (CanonicalBundle.coordForm_ne_zero (I := 𝓘(ℂ, E)) (b := b) hx)

/-- Changing the chart multiplies the coefficient by the determinant of the derivative
from the new coordinates to the old ones. -/
theorem coeff_change (q : M) {x : M} (hp : x ∈ (chartAt E p).source)
    (hq : x ∈ (chartAt E q).source) :
    coeff b s q x =
      LinearMap.det (tangentCoordChange 𝓘(ℂ, E) q p x : E →ₗ[ℂ] E) * coeff b s p x := by
  exact CanonicalBundle.trivializationAt_apply_snd_basis_eq_det_mul hp hq (s x) b

end CanonicalSection
end ComplexGeometry
