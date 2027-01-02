module

import ComplexGeometry.LineBundle.Canonical.CanonicalProduct
import ComplexGeometry.Fibration.DirectImage.CurveDirectImage
import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Manifold.Product.ComplexProductModel
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Direct image of a canonical power on a product over a curve

A trivialization of a canonical power on the compact factor identifies
the direct image of that power with the same power of the base.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory LineCocycle

attribute [local instance] productCharts isManifold_product

variable {F : Type*} {Y : Type}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
  [CompactSpace Y] [ConnectedSpace Y]

theorem canonicalPower_product_directImage (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B]
    {m : ℤ} (h : (canonicalOrder F Y : ℤ) ∣ m) :
    Nonempty (((canonicalLine ℂ B).power m).moduleSheaf ≅
      (holomorphicPushforward (contMDiff_product_snd (F := F) (D := ℂ) (X := Y) (B := B))).obj
        ((canonicalLine (F × ℂ) (Y × B)).power m).moduleSheaf) := by
  let pf := contMDiff_product_fst (F := F) (D := ℂ) (X := Y) (B := B)
  let ps := contMDiff_product_snd (F := F) (D := ℂ) (X := Y) (B := B)
  let C := (canonicalLine ℂ B).power m
  have ht : ((canonicalLine F Y).power m).IsTrivial := by
    apply (isTrivial_power_iff (canonicalLine F Y) m).mpr
    simpa only [orderOf_canonicalLine] using h
  have hc : ((canonicalLine F Y).power m).picardClass = 1 :=
    (picardClass_eq_one_iff _).mpr ht
  have he : (C.pullback ps).picardClass =
      ((canonicalLine (F × ℂ) (Y × B)).power m).picardClass := by
    have hh := (canonicalProductIso F ℂ Y B m).picardClass_eq
    rw [picardClass_tensor, ← PicardGroup.pullback_picardClass pf, hc, map_one, one_mul] at hh
    exact hh
  obtain ⟨η⟩ := (picardClass_eq_iff _ _).mp he
  have ho : IsOpenMap (Prod.snd : Y × B → B) := isOpenMap_snd
  have hs : Surjective (Prod.snd : Y × B → B) := by
    intro b
    exact ⟨⟨Classical.choice inferInstance, b⟩, rfl⟩
  have hpr : IsProperMap (Prod.snd : Y × B → B) := isProperMap_snd_of_compactSpace
  have hconn : ∀ b, (∀ (x : Y × B), Prod.snd x = b → Surjective
      (mfderiv 𝓘(ℂ, F × ℂ) 𝓘(ℂ) (Prod.snd : Y × B → B) x)) →
      IsPreconnected ((Prod.snd : Y × B → B) ⁻¹' {b}) := by
    intro b _
    apply IsConnected.isPreconnected
    convert (isConnected_univ (α := Y)).prod (isConnected_singleton (x := b)) using 1
    ext x
    simp
  exact ⟨C.curvePullbackDirectImageIso ps ho hs hpr hconn ≪≫
    (holomorphicPushforward ps).mapIso ((isoEquivModuleIso _ _) η)⟩

end ComplexGeometry
