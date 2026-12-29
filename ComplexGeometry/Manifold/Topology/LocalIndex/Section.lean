module

public import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceZero
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import ComplexGeometry.Manifold.Topology.LocalIndex.ChartOrientation
public import ComplexGeometry.Manifold.Topology.LocalIndex.VariableFrame

/-!
# Local multiplicities of a continuous tangent field
-/

public noncomputable section

open Bundle CategoryTheory Filter Function Module Set TauCeti Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold ENat
namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] {r : ℕ} (d : finrank ℂ E = r + 1)

local instance instRealTangent : VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : X → Type) :=
  VectorBundle.restrictScalars ℝ ℂ E _

variable {V : ∀ y : X, TangentSpace 𝓘(ℂ, E) y}
  (hV : Continuous fun y ↦ TotalSpace.mk' E y (V y))

theorem SurfaceZero.sectionIndex {x : X} (hx : V x = 0) {m : ℕ} (h : SurfaceZero V x m) :
    (VectorBundleOrientation.reindex (finCongr (by omega))
        (VectorBundleOrientation.complex E (TangentSpace 𝓘(ℂ, E) : X → Type))).sectionIndex
        (real_dimension_of_complex d) (complexFundamentalOrientation X d) hV x = m := by
  let q := finCongr (show 2 * finrank ℂ E = 2 * r + 2 by rw [d]; omega)
  let hE := real_dimension_of_complex d
  let η := Orientation.reindex ℝ E q (complexOrientation E)
  let o : HomologicalOrientation E E (2 * r + 2) := HomologicalOrientation.ofSimplyConnectedSpace 0 (η.localOrientation hE)
  have ho : o 0 = η.localOrientation hE :=
    HomologicalOrientation.ofSimplyConnectedSpace_apply_self _ _
  let φ := chartAt E x
  let U : TopologicalSpace.Opens X := ⟨φ.source, φ.open_source⟩
  let x' : U := ⟨x, mem_chart_source E x⟩
  let e := trivializationAt E (TangentSpace 𝓘(ℂ, E)) x
  have hu : (U : Set X) ⊆ e.baseSet := by
    rw [show e.baseSet = φ.source from TangentBundle.trivializationAt_baseSet (I := 𝓘(ℂ,E)) x]
    exact Subset.refl _
  let T := VectorBundleOrientation.reindex q
    (VectorBundleOrientation.complex E (TangentSpace 𝓘(ℂ, E) : X → Type))
  have hη : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ e.baseSet,
      e.mapOrientation (Fin (2 * r + 2)) hy (T y) = η :=
    .of_forall fun _ hy ↦ VectorBundleOrientation.mapOrientation_reindex_complex E _ q e hy
  have hj : IsOpenEmbedding (fun y : U ↦ φ y) := φ.isOpenEmbedding_restrict
  have hc := SurfaceIndex.chart_comap d x o ho
  change T.sectionIndex hE (complexFundamentalOrientation X d) hV x = _
  rw [T.sectionIndex_eq_localIndex_fiberCoord hE _ hV e U x'.property hx hu hη o ho,
    HomologicalOrientation.localIndex_eq_localIndex_of_apply_eq _ o _ hc.symm
      (p' := o.comap IsOpenEmbedding.id) (by rw [HomologicalOrientation.comap_id])]
  obtain ⟨A, u, g, hA, hA', ha, ha₀, hd, hg, hg₀, hm, he⟩ := h
  let P : E → E := fun t ↦ A t (g (u t).1, (u t).2)
  have hP : ∀ᶠ y : U in 𝓝 x', P (φ y.val) = id (fiberCoord hV e hu y) := by
    have ht : Tendsto (fun y : U ↦ y.val) (𝓝 x') (𝓝 x) := continuous_subtypeVal.tendsto x'
    filter_upwards [ht.eventually he] with y hy
    change modelDifferential E E (chartAt E x) y.val (V y.val) = P (φ y) at hy
    rw [← hy, id_eq, fiberCoord_apply]
    change mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x) y.val (V y.val) = _
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ, E)) (show y.val ∈ φ.source from y.property)]
    rfl
  obtain ⟨G, hG, hindex⟩ := o.exists_eventuallyEq_and_localIndex_comap_eq o hE hj
    IsOpenEmbedding.id (φ := P) (f := fiberCoord hV e hu) (x := x') hP
  exact hindex.trans (SurfaceIndex.localIndex o hE hA hA' ha ha₀ hd hg hg₀ hm hG)

end ComplexGeometry
