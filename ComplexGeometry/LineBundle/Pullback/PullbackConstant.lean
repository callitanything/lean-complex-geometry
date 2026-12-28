module

public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Triviality of a constant pullback of a line bundle
-/

public section

open scoped ContDiff Manifold

namespace ComplexGeometry

theorem LineCocycle.isTrivial_pullback_const {F Y E X ι : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
    (L : LineCocycle E X ι) (a : X) :
    (L.pullback (contMDiff_const : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (fun _ : Y ↦ a))).IsTrivial := by
  refine ⟨⟨fun _ ↦ 1, ?_⟩, fun _ ↦ one_ne_zero⟩
  intro i
  exact (contMDiff_const (c := L.coeff (fun _ ↦ 1) i a)).contMDiffOn

end ComplexGeometry
