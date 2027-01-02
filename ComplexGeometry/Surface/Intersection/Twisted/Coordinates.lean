module

public import ComplexGeometry.Surface.Intersection.Twisted.TangentCore
import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Basic
import ComplexGeometry.Manifold.Topology.LocalIndex.ChartOrientation
import TauCeti.Topology.VectorBundle.RestrictScalars

/-!
# A holomorphic map germ at a zero of a twisted field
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

theorem chart_comap_subset (x : X) (o : HomologicalOrientation F F (2 * r + 2))
    (ho : o 0 = (Orientation.reindex ℝ F (finCongr (show 2 * finrank ℂ F = 2 * r + 2 by
      rw [d]; omega)) (complexOrientation F)).localOrientation (real_dimension_of_complex d))
    (U : Opens X) (hx : x ∈ U) (hu : (U : Set X) ⊆ (chartAt F x).source)
    (hj : IsOpenEmbedding (fun y : U ↦ chartAt F x y)) :
    (o.comap hj) ⟨x,hx⟩ =
      ((complexFundamentalOrientation X d).comap U.isOpenEmbedding') ⟨x,hx⟩ := by
  let W : Opens X := ⟨(chartAt F x).source, (chartAt F x).open_source⟩
  have hw : IsOpenEmbedding (fun z : U ↦ (⟨z.val,hu z.property⟩ : W)) := Opens.isOpenEmbedding_of_le (show U ≤ W from hu)
  have hwφ : IsOpenEmbedding (fun z : W ↦ chartAt F x z) := (chartAt F x).isOpenEmbedding_restrict
  rw [← o.comap_comap_of_comp_eq hwφ hw hj rfl,
    ← (complexFundamentalOrientation X d).comap_comap_of_comp_eq W.isOpenEmbedding' hw
      U.isOpenEmbedding' rfl]
  apply (hw.localOrientationEquiv ⟨x,hx⟩ (2 * r + 2)).injective
  rw [HomologicalOrientation.localOrientationEquiv_comap_apply,
    HomologicalOrientation.localOrientationEquiv_comap_apply]
  exact chart_comap d x o ho

variable (V : ∀ y : X, TangentSpace 𝓘(ℂ,F) y)

def localField (x : X) (t : F) : F :=
  let y := (chartAt F x).symm t
  L.factor (L.indexAt x) (L.indexAt y) y •
    modelDifferential F F (chartAt F x) y (V y)

omit [FiniteDimensional ℂ F] [T2Space X] in
theorem localField_coord (x y : X) (hy : y ∈ (chartAt F x).source) :
    localField L V x (chartAt F x y) = (vectorCore L).coordChange y x y (V y) := by
  unfold localField
  rw [(chartAt F x).left_inv hy, core_coord L V x y hy]

omit [T2Space X] in
theorem localField_analytic (hv : HolomorphicField L V) (x : X) :
    AnalyticAt ℂ (localField L V x) (chartAt F x x) :=
  (analyticAt_symm_chart_iff x (mem_chart_source F x)).mpr (hv x)

omit [FiniteDimensional ℂ F] in
theorem localField_isolated (hfin : {y | V y = 0}.Finite) (x : X) (hx : V x = 0) :
    ∀ᶠ z in 𝓝[≠] (chartAt F x x), localField L V x z ≠ localField L V x (chartAt F x x) := by
  let φ := chartAt F x
  have hφ : x ∈ φ.source := mem_chart_source F x
  have hc : IsClosed ({y | V y = 0} \ {x}) := hfin.sdiff.isClosed
  have hn : ∀ᶠ y in 𝓝 x, y ∉ {y | V y = 0} \ {x} :=
    hc.isOpen_compl.mem_nhds (by simp)
  have hu : ∀ᶠ y in 𝓝 x, y ∈ (vectorCore L).baseSet x :=
    ((vectorCore L).isOpen_baseSet x).mem_nhds ⟨hφ,L.mem_domain x⟩
  have ht : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    simpa only [φ.left_inv hφ] using (φ.continuousAt_symm (φ.map_source hφ)).tendsto
  rw [localField_coord L V x x hφ, hx]
  have hzero : (vectorCore L).coordChange x x x (0 : TangentSpace 𝓘(ℂ,F) x) = (0 : F) :=
    map_zero ((vectorCore L).coordChange x x x)
  rw [hzero]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (φ.open_target.mem_nhds (φ.map_source hφ)), mem_nhdsWithin_of_mem_nhds (ht.eventually hn),
    mem_nhdsWithin_of_mem_nhds (ht.eventually hu)] with t hne ht' ho hs
  have he : φ.symm t ≠ x := fun h ↦ hne (show t = φ x by rw [← h, φ.right_inv ht'])
  have hcoord := localField_coord L V x (φ.symm t) (φ.map_target ht')
  rw [show chartAt F x = φ from rfl, φ.right_inv ht'] at hcoord
  rw [hcoord]
  intro h
  have hback := (vectorCore L).coordChange_comp (φ.symm t) x (φ.symm t) (φ.symm t)
    ⟨⟨(vectorCore L).mem_baseSet_at _,hs⟩,(vectorCore L).mem_baseSet_at _⟩ (V (φ.symm t))
  rw [h, map_zero] at hback
  exact ho ⟨(hback.trans ((vectorCore L).coordChange_self _ _
    ((vectorCore L).mem_baseSet_at (φ.symm t)) (V (φ.symm t)))).symm, he⟩

end ComplexGeometry.SurfaceIndex
