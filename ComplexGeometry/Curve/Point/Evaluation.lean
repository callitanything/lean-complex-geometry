module

public import ComplexGeometry.Curve.Point.Section
import ComplexGeometry.LineBundle.Bundle
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Kernel of evaluation and the change in dimension at one point

The coordinate of evaluation depends on the preferred frame. Its
kernel and surjectivity are intrinsic.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.LineCocycle

variable {B ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  {s : L.sections} {b : B}

def evaluate (K : LineCocycle ℂ B κ) (b : B) : K.sections →ₗ[ℂ] ℂ where
  toFun t := t.val b
  map_add' := by
    intro a c
    rfl
  map_smul' := by
    intro r a
    rfl

def applyToSection (s : L.sections) (K : LineCocycle ℂ B κ) :
    L.Hom K →ₗ[ℂ] K.sections where
  toFun a := a.mapSections s
  map_add' := by
    intro a c
    apply Subtype.ext
    funext x
    change (a.val x + c.val x) * s.val x = a.val x * s.val x + c.val x * s.val x
    ring
  map_smul' := by
    intro r a
    apply Subtype.ext
    funext x
    change (r * a.val x) * s.val x = r * (a.val x * s.val x)
    ring

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem surjective_evaluate {t : K.sections} (ht : t.val b ≠ 0) :
    Surjective (K.evaluate b) := by
  intro z
  refine ⟨(z / t.val b) • t, ?_⟩
  change (z / t.val b) * t.val b = z
  exact div_mul_cancel₀ z ht

variable [ConnectedSpace B]

theorem IsPointSection.injective (h : IsPointSection s b) (K : LineCocycle ℂ B κ) :
    Injective (applyToSection s K) := by
  intro a c he
  exact eq_hom_of_mapSections_eq (L.dense_nonzero h.ne_zero) he

theorem IsPointSection.range_eq_ker (h : IsPointSection s b) (K : LineCocycle ℂ B κ) :
    LinearMap.range (applyToSection s K) = LinearMap.ker (K.evaluate b) := by
  ext t
  change (∃ a : L.Hom K, a.mapSections s = t) ↔ t.val b = 0
  exact h.dividesSection_iff t

variable [CompactSpace B] [T2Space B]

theorem IsPointSection.finrank_eq_add (h : IsPointSection s b) (K : LineCocycle ℂ B κ) :
    finrank ℂ K.sections = finrank ℂ (L.Hom K) + finrank ℂ (LinearMap.range (K.evaluate b)) := by
  let := K.finiteDimensional_sections
  have hh := (K.evaluate b).finrank_range_add_finrank_ker
  rw [← h.range_eq_ker K, LinearMap.finrank_range_of_inj (h.injective K)] at hh
  omega

theorem IsPointSection.finrank_eq_succ (h : IsPointSection s b) {t : K.sections} (ht : t.val b ≠ 0) :
    finrank ℂ K.sections = finrank ℂ (L.Hom K) + 1 := by
  rw [h.finrank_eq_add K]
  have he : LinearMap.range (K.evaluate b) = ⊤ := LinearMap.range_eq_top.mpr (surjective_evaluate ht)
  rw [he]
  simp

end ComplexGeometry.LineCocycle
