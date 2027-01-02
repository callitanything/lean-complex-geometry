module

public import ComplexGeometry.AnalyticSet.Equation.ReducedPair
import ComplexGeometry.Analysis.Hypersurface.Reduced.MarkedEquationsAt
public import ComplexGeometry.Analysis.Hypersurface.Reduced.MarkedEquation
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Local equations with a given pair of multiplicities

These belong to the manifold and need no choices of coordinates in their
statements. Two lists with the same inputs up to units give associated
equations for each pair, including pairs missing from one list.
-/

public section

open Filter Set IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HasReducedPairAt

variable {E M J K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype J] [Fintype K]
  {x : M} {f g f' g' : M → ℂ} {s : J → M → ℂ} {m a : J → ℕ}
  {s' : K → M → ℂ} {m' a' : K → ℕ}

theorem nonempty (h : HasReducedPairAt E f g s m a x) (hf : f x = 0) : Nonempty J := by
  have hz : (f ∘ (chartAt E x).symm) (chartAt E x x) = 0 := by
    simpa [Function.comp_def, (chartAt E x).left_inv (mem_chart_source E x)] using hf
  exact ReducedEquationsAt.nonempty h hz

theorem marked_ne_zero (h : HasReducedPairAt E f g s m a x)
    (hf : f x ≠ 0) (w : ℕ × ℕ) : markedEquation s m a w x ≠ 0 := by
  have hn : (f ∘ (chartAt E x).symm) (chartAt E x x) ≠ 0 := by
    simpa [Function.comp_def, (chartAt E x).left_inv (mem_chart_source E x)] using hf
  have hn' := h.markedEquation_ne_zero hn w
  simpa [markedEquation, Function.comp_def, (chartAt E x).left_inv (mem_chart_source E x)] using hn'

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem regular_marked (h : HasReducedPairAt E f g s m a x) (w : ℕ × ℕ) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (markedEquation s m a w) x := by
  apply (analyticAt_symm_chart_iff x (mem_chart_source E x)).mp
  exact analyticAt_markedEquation h.equations m a w

theorem associated_marked (h : HasReducedPairAt E f g s m a x)
    (h' : HasReducedPairAt E f' g' s' m' a' x)
    (hf : LocallyAssociatedAt E f f' x) (hg : LocallyAssociatedAt E g g' x) (w : ℕ × ℕ) :
    LocallyAssociatedAt E (markedEquation s m a w) (markedEquation s' m' a' w) x := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hf' := (locallyAssociatedAt_iff_chart hx h.first h'.first).mp hf
  have hg' := (locallyAssociatedAt_iff_chart hx h.second h'.second).mp hg
  have ha : AnalyticAt ℂ (markedEquation s m a w ∘ e.symm) (e x) :=
    analyticAt_markedEquation h.equations m a w
  have ha' : AnalyticAt ℂ (markedEquation s' m' a' w ∘ e.symm) (e x) :=
    analyticAt_markedEquation h'.equations m' a' w
  apply (locallyAssociatedAt_iff_chart hx ha ha').mpr
  exact h.associated_markedEquation h' hf' hg' w

theorem associated_products (h : HasReducedPairAt E f g s m a x)
    {W : Finset (ℕ × ℕ)} (hw : ∀ i, (m i, a i) ∈ W) :
    LocallyAssociatedAt E (fun y ↦ ∏ w : W, markedEquation s m a w.val y ^ w.val.1) f x ∧
    LocallyAssociatedAt E (fun y ↦ ∏ w : W, markedEquation s m a w.val y ^ w.val.2) g x := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hp := ReducedEquationsAt.associated_products h hw
  have ha1 : AnalyticAt ℂ ((fun y ↦ ∏ w : W, markedEquation s m a w.val y ^ w.val.1) ∘ e.symm) (e x) :=
    analyticAt_prod_pow (fun w : W ↦ analyticAt_markedEquation h.equations m a w.val) (fun w ↦ w.val.1)
  have ha2 : AnalyticAt ℂ ((fun y ↦ ∏ w : W, markedEquation s m a w.val y ^ w.val.2) ∘ e.symm) (e x) :=
    analyticAt_prod_pow (fun w : W ↦ analyticAt_markedEquation h.equations m a w.val) (fun w ↦ w.val.2)
  constructor
  · apply (locallyAssociatedAt_iff_chart hx ha1 h.first).mpr
    exact hp.1
  · apply (locallyAssociatedAt_iff_chart hx ha2 h.second).mpr
    exact hp.2

end ComplexGeometry.HasReducedPairAt
