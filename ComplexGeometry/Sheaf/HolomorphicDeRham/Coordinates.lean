module

public import ComplexGeometry.Sheaf.HolomorphicDeRham.Cotangent
public import ComplexGeometry.Surface.OneForm.DeRham.TopPrimitive
public import ComplexGeometry.Manifold.Canonical.Coordinates.ChartFrame

/-!
# Coefficients of a holomorphic covector in a coordinate chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}
  {I : Type} (e : Basis I ℂ E)
  {a : X}

/-- Components in a fixed chart, evaluated on the model basis. -/
def coefficient (h : U ≤ chartOpen E a) (i : I) :
    sections E U →ₗ[ℂ] HolomorphicFunction E U where
  toFun s := ⟨fun y ↦ s.val y (tangentCoordChange 𝓘(ℂ,E) a y.val y.val (e i)),by
    intro y
    have hd := ((regular s y.property).chart (a := a) (h y.property))
    have hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞
        (fun z ↦ chartCovector (representative s.val) a z (e i)) y.val :=
      hd.clm_apply contMDiffAt_const
    apply ((contMDiffAt_subtype_iff (x := y)).mpr hf).congr_of_eventuallyEq
    filter_upwards with z
    simp only [chartCovector,representative_apply _ z.property]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficient_smul (h : U ≤ chartOpen E a) (i : I)
    (f : HolomorphicFunction E U) (s : sections E U) :
    coefficient e h i (f • s) = f * coefficient e h i s := rfl

variable [FiniteDimensional ℂ E]

/-- Coordinate covectors over the chart domain. -/
def frame (a : X) (i : I) : sections E (chartOpen E a) := by
  let η : E → E →L[ℂ] ℂ := fun _ ↦ (e.coord i).toContinuousLinearMap
  refine ⟨fun y ↦ fromChart a η y.val,?_⟩
  intro x hx
  apply (regularAt_fromChart (η := η) (a := a) hx contDiffAt_const).congr
  filter_upwards [(chartOpen E a).isOpen.eventually_mem hx] with y hy
  rw [representative_apply _ hy]

theorem coefficient_frame [DecidableEq I] (h : U ≤ chartOpen E a) (i j : I) :
    coefficient e h i (restrict h (frame e a j)) = if j = i then 1 else 0 := by
  ext y
  change chartCovector (fromChart a (fun _ ↦ (e.coord j).toContinuousLinearMap))
    a y.val (e i) = _
  rw [chartCovector_fromChart (h y.property)]
  split <;> simp_all

end ComplexGeometry.HolomorphicDeRham
