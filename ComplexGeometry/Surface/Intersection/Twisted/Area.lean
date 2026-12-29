module

public import ComplexGeometry.Surface.Intersection.Twisted.TangentCore
public import ComplexGeometry.Surface.Intersection.Twisted.Cutoff
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVectorChange

/-!
# The determinant pairing for complementary tangent fields
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable {X ι : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι)
open Bundle TopologicalSpace

variable (e : E ≃ₗ[ℂ] ℂ × ℂ)

/-- The complementary line in a two-dimensional tangent plane. -/
abbrev otherLine := L.homLine ((canonicalLine E X).power (-1 : ℤ))

theorem frame_domain (x : X) :
    (vectorCore (otherLine L)).baseSet x = (vectorCore L).baseSet x := by
  ext y
  change y ∈ (chartAt E x).source ∧
      (y ∈ L.domain (L.indexAt x) ∧ y ∈ (chartAt E x).source) ↔
      y ∈ (chartAt E x).source ∧ y ∈ L.domain (L.indexAt x)
  tauto

theorem area_in_frame (v w : E) {x y : X} (hy : y ∈ (vectorCore L).baseSet x) :
    surfaceArea e ((vectorCore L).coordChange y x y v)
      ((vectorCore (otherLine L)).coordChange y x y w) = surfaceArea e v w := by
  let g := (tangentCoordChange 𝓘(ℂ,E) y x y).toLinearMap
  let a := L.factor (L.indexAt x) (L.indexAt y) y
  let b := transition E x y y
  have ha : a ≠ 0 := L.factor_ne_zero hy.2 (L.mem_domain y)
  have hb : b ≠ 0 := transition_ne_zero hy.1 (mem_chart_source E y)
  change surfaceArea e (a • g v) ((a ^ (-1 : ℤ) * b ^ (-1 : ℤ)) • g w) = _
  have h₁ : surfaceArea e (a • g v) (g w) = a * surfaceArea e (g v) (g w) := by
    simp only [surfaceArea_apply, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [map_smul,smul_eq_mul,h₁,surfaceArea_map]
  change (a ^ (-1 : ℤ) * b ^ (-1 : ℤ)) * (a * (b * _)) = _
  rw [zpow_neg_one,zpow_neg_one]
  field_simp

omit [FiniteDimensional ℂ E] in
theorem in_frame_ne {x y : X} (hy : y ∈ (vectorCore L).baseSet x) {v : E} (hv : v ≠ 0) :
    (vectorCore L).coordChange y x y v ≠ 0 := by
  intro he
  have hm : y ∈ (vectorCore L).baseSet y := (vectorCore L).mem_baseSet_at y
  have h := (vectorCore L).coordChange_comp y x y y ⟨⟨hm,hy⟩,hm⟩ v
  rw [he,map_zero,(vectorCore L).coordChange_self y y hm] at h
  exact hv h.symm

end ComplexGeometry.SurfaceIndex
