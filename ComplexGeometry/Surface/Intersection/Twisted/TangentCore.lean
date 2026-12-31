module

public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Coordinates for a line mapping to the tangent bundle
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

/-- Fiber coordinates for linear maps from a line to the tangent bundle. -/
@[expose] def vectorCore : VectorBundleCore ℂ X E X where
  baseSet x := (chartAt E x).source ∩ L.domain (L.indexAt x)
  isOpen_baseSet x := (chartAt E x).open_source.inter (L.domain _).isOpen
  indexAt := id
  mem_baseSet_at x := ⟨mem_chart_source E x,L.mem_domain x⟩
  coordChange x y z := L.factor (L.indexAt y) (L.indexAt x) z • tangentCoordChange 𝓘(ℂ,E) x y z
  coordChange_self := by
    intro x z hz v
    rw [L.self _ _ hz.2, one_smul]
    exact (tangentBundleCore 𝓘(ℂ,E) X).coordChange_self (achart E x) z hz.1 v
  continuousOn_coordChange := by
    intro x y
    refine ContinuousOn.smul ((L.regular _ _).continuousOn.mono ?_)
      (((tangentBundleCore 𝓘(ℂ,E) X).continuousOn_coordChange (achart E x) (achart E y)).mono ?_)
    · exact fun _ hz ↦ ⟨hz.2.2,hz.1.2⟩
    · exact fun _ hz ↦ ⟨hz.1.1,hz.2.1⟩
  coordChange_comp := by
    intro x y z t ht v
    change L.factor (L.indexAt z) (L.indexAt y) t • tangentCoordChange 𝓘(ℂ,E) y z t
        (L.factor (L.indexAt y) (L.indexAt x) t • tangentCoordChange 𝓘(ℂ,E) x y t v) =
      L.factor (L.indexAt z) (L.indexAt x) t • tangentCoordChange 𝓘(ℂ,E) x z t v
    rw [map_smul, (tangentBundleCore 𝓘(ℂ,E) X).coordChange_comp
      (achart E x) (achart E y) (achart E z) t ⟨⟨ht.1.1.1,ht.1.2.1⟩,ht.2.1⟩ v, smul_smul,
      mul_comm, L.comp _ _ _ t ht.2.2 ht.1.2.2 ht.1.1.2]

variable (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y)

/-- Holomorphicity in the chart and the line frame at the center. -/
@[expose] def HolomorphicField : Prop :=
  ∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
    (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
      modelDifferential E E (chartAt E x) y (V y)) x

omit [FiniteDimensional ℂ E] in
theorem core_coord (x y : X) (hy : y ∈ (chartAt E x).source) :
    (vectorCore L).coordChange y x y (V y) = L.factor (L.indexAt x) (L.indexAt y) y •
      modelDifferential E E (chartAt E x) y (V y) := by
  change _ = _ • mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (chartAt E x) y (V y)
  rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ, E)) hy]
  rfl

omit [FiniteDimensional ℂ E] in
theorem continuous_field (h : HolomorphicField L V) :
    Continuous fun y ↦ TotalSpace.mk' E y (E := (vectorCore L).Fiber) (V y) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  refine (FiberBundle.continuousAt_section E (E := (vectorCore L).Fiber) (s := fun y ↦ V y) x).mpr ?_
  apply (h x).continuousAt.congr
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  exact (core_coord L V x y hy).symm

end ComplexGeometry.SurfaceIndex
