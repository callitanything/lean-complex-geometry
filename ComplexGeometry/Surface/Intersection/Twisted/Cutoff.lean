module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity.Finset
public import ComplexGeometry.LineBundle.Bundle
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Compact

/-!
# Cutting off continuous sections in preferred coordinates
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open Bundle
variable {X F I : Type} [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℂ F]
  (Z : VectorBundleCore ℂ X F I)

/-- Continuity of a section expressed in preferred coordinates. -/
@[expose] def InCore (s : X → F) : Prop :=
  ∀ x, ContinuousAt (fun y ↦ Z.coordChange (Z.indexAt y) (Z.indexAt x) y (s y)) x

theorem inCore_iff (s : X → F) :
    InCore Z s ↔ Continuous (fun y ↦ TotalSpace.mk' F (E := Z.Fiber) y (s y)) := by
  rw [continuous_iff_continuousAt]
  exact forall_congr' fun x ↦
    (FiberBundle.continuousAt_section F (E := Z.Fiber) (s := fun y ↦ s y) x).symm

theorem inCore_sum {J : Type} {s : J → X → F} (h : ∀ j, InCore Z (s j)) (u : Finset J) :
    InCore Z (fun x ↦ ∑ j ∈ u, s j x) := by
  intro x
  simp only [map_sum]
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (continuousAt_const (x := x) (y := (0 : F)))
  | @insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j x).add ih

theorem inCore_at {s : X → F} (h : InCore Z s) {i : I} {x : X} (hx : x ∈ Z.baseSet i) :
    ContinuousAt (fun y ↦ Z.coordChange (Z.indexAt y) i y (s y)) x := by
  have hu := (Z.isOpen_baseSet i).mem_nhds hx
  have hv := (Z.isOpen_baseSet _).mem_nhds (Z.mem_baseSet_at x)
  apply ((Z.continuousOn_coordChange (Z.indexAt x) i).continuousAt (inter_mem hv hu)
    |>.clm_apply (h x)).congr
  filter_upwards [hu, hv] with y hy hy'
  exact Z.coordChange_comp _ _ _ y ⟨⟨Z.mem_baseSet_at y,hy'⟩,hy⟩ (s y)

theorem localize (i : I) (c : C(X,ℝ)) (hc : tsupport c ⊆ Z.baseSet i)
    {v : X → F} (hv : ContinuousOn v (Z.baseSet i)) :
    InCore Z (fun y ↦ (c y : ℂ) • Z.coordChange i (Z.indexAt y) y (v y)) := by
  intro x
  by_cases hx : x ∈ tsupport c
  · have hu := (Z.isOpen_baseSet i).mem_nhds (hc hx)
    have hw := (Z.isOpen_baseSet _).mem_nhds (Z.mem_baseSet_at x)
    have hq := (Z.continuousOn_coordChange i (Z.indexAt x)).continuousAt (inter_mem hu hw)
    have hc' : ContinuousAt (fun y ↦ (c y : ℂ)) x :=
      Complex.continuous_ofReal.continuousAt.comp c.continuous.continuousAt
    apply (hc'.smul (hq.clm_apply (hv.continuousAt hu))).congr
    filter_upwards [hu,hw] with y hy hy'
    rw [map_smul,Z.coordChange_comp i _ _ y ⟨⟨hy,Z.mem_baseSet_at _⟩,hy'⟩]
    rfl
  · apply (continuousAt_const (y := (0 : F))).congr
    filter_upwards [isClosed_tsupport c |>.isOpen_compl |>.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

end ComplexGeometry.SurfaceIndex
