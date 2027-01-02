module

import ComplexGeometry.Surface.Intersection.Twisted.Coordinates
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import ComplexGeometry.Surface.Intersection.Twisted.TangentCore
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex
import ComplexGeometry.Manifold.Topology.LocalIndex.Positivity
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# Positive section index in the complex orientation
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open Bundle CategoryTheory TopologicalSpace
open scoped TauCeti.ComplexManifold ENat

variable {F X ι : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [TopologicalSpace X] [T2Space X] [ChartedSpace F X]
  [IsManifold 𝓘(ℂ,F) ∞ X] {r : ℕ} (d : finrank ℂ F = r+1) (L : LineCocycle F X ι)

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

local instance realVectorCore : VectorBundle ℝ F (vectorCore L).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ F _

theorem sectionIndex_pos (V : ∀ y : X, TangentSpace 𝓘(ℂ,F) y)
    (hv : HolomorphicField L V) (hfin : {y | V y = 0}.Finite) {x : X} (hx : V x = 0) :
    0 < (VectorBundleOrientation.reindex (finCongr (show 2 * finrank ℂ F = 2 * r + 2 by omega))
        (VectorBundleOrientation.complex F (vectorCore L).Fiber)).sectionIndex
        (real_dimension_of_complex d) (complexFundamentalOrientation X d)
        (continuous_field L V hv) x := by
  let q := finCongr (show 2 * finrank ℂ F = 2 * r + 2 by rw [d]; omega)
  let hF := real_dimension_of_complex d
  let η := Orientation.reindex ℝ F q (complexOrientation F)
  let o : HomologicalOrientation F F (2 * r + 2) :=
    HomologicalOrientation.ofSimplyConnectedSpace 0 (η.localOrientation hF)
  have ho : o 0 = η.localOrientation hF :=
    HomologicalOrientation.ofSimplyConnectedSpace_apply_self _ _
  let φ := chartAt F x
  let e := (vectorCore L).localTriv x
  let U : Opens X := ⟨e.baseSet, e.open_baseSet⟩
  let W : Opens X := ⟨φ.source, φ.open_source⟩
  have hu : (U : Set X) ⊆ e.baseSet := Subset.refl _
  have hw : U ≤ W := fun y hy ↦ (show y ∈ (vectorCore L).baseSet x from hy).1
  let x' : U := ⟨x,(vectorCore L).mem_baseSet_at x⟩
  let T := VectorBundleOrientation.reindex q
    (VectorBundleOrientation.complex F (vectorCore L).Fiber)
  let : MemTrivializationAtlas e := ⟨x,rfl⟩
  have hη : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ e.baseSet,
      e.mapOrientation (Fin (2 * r + 2)) hy (T y) = η :=
    .of_forall fun _ hy ↦ VectorBundleOrientation.mapOrientation_reindex_complex F _ q e hy
  have hj : IsOpenEmbedding (fun y : U ↦ φ y) :=
    φ.isOpenEmbedding_restrict.comp (Opens.isOpenEmbedding_of_le hw)
  have hc := chart_comap_subset d x o ho U x'.property hw hj
  have hV := continuous_field L V hv
  change 0 < T.sectionIndex hF (complexFundamentalOrientation X d) hV x
  rw [T.sectionIndex_eq_localIndex_fiberCoord hF _ hV e U x'.property hx hu hη o ho,
    HomologicalOrientation.localIndex_eq_localIndex_of_apply_eq _ o _ hc.symm
      (p' := o.comap IsOpenEmbedding.id) (by rw [HomologicalOrientation.comap_id])]
  have hP : ∀ᶠ y : U in 𝓝 x', localField L V x (φ y.val) = id (fiberCoord hV e hu y) := by
    apply Eventually.of_forall
    intro y
    exact (localField_coord L V x y.val (hw y.property)).trans (fiberCoord_apply hV e hu y).symm
  obtain ⟨G, hG, hindex⟩ := o.exists_eventuallyEq_and_localIndex_comap_eq o hF hj
    IsOpenEmbedding.id (φ := localField L V x) (f := fiberCoord hV e hu) (x := x') hP
  rw [hindex]
  apply localIndex_pos o hF
  · exact (localField_analytic L V hv x).congr hG.symm
  filter_upwards [hG.filter_mono nhdsWithin_le_nhds, localField_isolated L V hfin x hx]
    with t ht ht'
  simpa only [ht,hG.eq_of_nhds] using ht'

end ComplexGeometry.SurfaceIndex
