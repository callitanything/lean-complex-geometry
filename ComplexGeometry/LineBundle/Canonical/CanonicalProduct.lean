module

import ComplexGeometry.Manifold.Product.ProductTransition
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Presentation
public import ComplexGeometry.Manifold.Product.ComplexProductModel

/-!
# Exterior products of pluricanonical sections

The same statement applies to negative powers and to degree zero.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D X B : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace B] [ChartedSpace D B]
  [IsManifold 𝓘(ℂ, F) ∞ X] [IsManifold 𝓘(ℂ, D) ∞ B]

attribute [local instance] productCharts isManifold_product

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ D]

variable (F D X B) in
/-- Compare the two pulled-back powers with the power on the product. -/
def canonicalProductIso (m : ℤ) :
    ((((canonicalLine F X).power m).pullback (contMDiff_product_fst (F := F) (D := D) (X := X) (B := B))).tensor
      (((canonicalLine D B).power m).pullback (contMDiff_product_snd (F := F) (D := D) (X := X) (B := B)))).Iso
      ((canonicalLine (F × D) (X × B)).power m) :=
  LineCocycle.isoOfFactorEq _ _ (by
    intro x
    filter_upwards [(chartAt (F × D) x).open_source.mem_nhds (mem_chart_source (F × D) x)] with y hy
    change transition F y.1 x.1 y.1 ^ m * transition D y.2 x.2 y.2 ^ m =
      transition (F × D) y x y ^ m
    rw [transition_product y x y (mem_chart_source (F × D) y) hy, mul_zpow]
  )

@[simp]
theorem canonicalProductIso_apply (m : ℤ) (x : X × B) :
    (canonicalProductIso F D X B m).hom.val x = 1 := by
  rfl

/-- Bilinear exterior product of sections of the same power. -/
def canonicalPowerProduct (m : ℤ) :
    canonicalPower F X m →ₗ[ℂ] canonicalPower D B m →ₗ[ℂ] canonicalPower (F × D) (X × B) m :=
  LinearMap.mk₂ ℂ
    (fun s t ↦ ⟨fun x ↦ s.val x.1 * t.val x.2, by
      let L := ((canonicalLine F X).power m).pullback (contMDiff_product_fst (F := F) (D := D) (X := X) (B := B))
      let K := ((canonicalLine D B).power m).pullback (contMDiff_product_snd (F := F) (D := D) (X := X) (B := B))
      let a : L.sections := ((canonicalLine F X).power m).pullbackSections contMDiff_product_fst s
      let b : K.sections := ((canonicalLine D B).power m).pullbackSections contMDiff_product_snd t
      let z := (canonicalProductIso F D X B m).sectionsEquivComplex (L.tensorSections K a b)
      have hz : z.val = fun x ↦ s.val x.1 * t.val x.2 := by
        funext x
        change (canonicalProductIso F D X B m).hom.val x * (a.val x * b.val x) = _
        rw [canonicalProductIso_apply, one_mul]
        rfl
      rw [← hz]
      exact z.property
    ⟩)
    (by
      intro a b t
      ext x
      simp [add_mul]
    )
    (by
      intro c a t
      ext x
      simp [mul_assoc]
    )
    (by
      intro a b t
      ext x
      simp [mul_add]
    )
    (by
      intro c a t
      ext x
      simp [mul_left_comm]
    )

@[simp]
theorem canonicalPowerProduct_apply (m : ℤ) (s : canonicalPower F X m)
    (t : canonicalPower D B m) (x : X × B) :
    (canonicalPowerProduct m s t).val x = s.val x.1 * t.val x.2 := by
  rfl

theorem canonicalPowerProduct_ne_zero (m : ℤ) (s : canonicalPower F X m)
    (t : canonicalPower D B m) (hs : ∀ x, s.val x ≠ 0) (ht : ∀ y, t.val y ≠ 0)
    (x : X × B) : (canonicalPowerProduct m s t).val x ≠ 0 := by
  exact mul_ne_zero (hs x.1) (ht x.2)

end ComplexGeometry
