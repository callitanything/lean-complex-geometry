module

public import ComplexGeometry.LineBundle.Section.Jacobian.Section

/-!
# An orientation change accompanying an interchange of pencil generators
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {H : LineCocycle E M ι} (k : Basis (Fin 2) ℂ E)
  (s t : H.sections)

theorem weightedJacobian_reindex_swap {n : ℕ} (u : (H.power n).sections) :
    weightedJacobian (k.reindex (Equiv.swap 0 1)) t s u = weightedJacobian k s t u := by
  apply Subtype.ext
  funext x
  rw [weightedJacobian_apply,weightedJacobian_apply]
  simp only [weightedWedge,planeWedge,Basis.reindex_apply,Equiv.symm_swap,
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

end ComplexGeometry.LineCocycle
