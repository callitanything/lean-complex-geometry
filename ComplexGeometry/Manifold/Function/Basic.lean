module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The coefficient ring for holomorphic sections

Work over the complex numbers. The ring is Mathlib's ring of smooth maps
over this field. Composition makes sense for unequal model dimensions.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Holomorphic scalar functions with the operations used by the structure sheaf. -/
abbrev HolomorphicFunction (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  C^∞⟮𝓘(ℂ, E), M; 𝓘(ℂ), ℂ⟯

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] {f : M → N}

/-- Pullback of scalar functions. -/
def holomorphicPullback (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    HolomorphicFunction F N →+* HolomorphicFunction E M where
  toFun g := ⟨g ∘ f, g.contMDiff.comp hf⟩
  map_one' := by
    ext x
    rfl
  map_mul' := by
    intro g h
    ext x
    rfl
  map_zero' := by
    ext x
    rfl
  map_add' := by
    intro g h
    ext x
    rfl

/-- Pullback of a holomorphic function along a holomorphic map is composition. -/
@[simp]
theorem holomorphicPullback_apply (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    (g : HolomorphicFunction F N) (x : M) : holomorphicPullback hf g x = g (f x) := by
  rfl

@[simp]
theorem holomorphicPullback_id :
    holomorphicPullback (contMDiff_id (I := 𝓘(ℂ, E)) (M := M)) =
      RingHom.id (HolomorphicFunction E M) := by
  ext g x
  rfl

theorem holomorphicPullback_comp {G P : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace P] [ChartedSpace G P] {g : N → P}
    (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, G) ∞ g) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    holomorphicPullback (hg.comp hf) = (holomorphicPullback hf).comp (holomorphicPullback hg) := by
  ext h x
  rfl

/-- Restriction used by the structure sheaf. -/
abbrev holomorphicRestrict {U V : Opens M} (h : U ≤ V) :
    HolomorphicFunction E V →+* HolomorphicFunction E U :=
  ContMDiffMap.restrictRingHom 𝓘(ℂ, E) 𝓘(ℂ) ℂ h

@[simp]
theorem holomorphicRestrict_apply {U V : Opens M} (h : U ≤ V)
    (g : HolomorphicFunction E V) (x : U) :
    holomorphicRestrict h g x = g (Opens.inclusion h x) := by
  rfl

/-- A unit is exactly a function with no zeros, including on disconnected opens. -/
theorem isUnit_holomorphicFunction_iff (g : HolomorphicFunction E M) :
    IsUnit g ↔ ∀ x, g x ≠ 0 := by
  constructor
  · intro hg x
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hg
    have hx := congrArg (fun h : HolomorphicFunction E M ↦ h x) hv
    intro hz
    simp [hz] at hx
  · intro hg
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨fun x ↦ (g x)⁻¹, g.contMDiff.inv₀ hg⟩, ?_⟩
    ext x
    change g x * (g x)⁻¹ = 1
    exact mul_inv_cancel₀ (hg x)

end ComplexGeometry
