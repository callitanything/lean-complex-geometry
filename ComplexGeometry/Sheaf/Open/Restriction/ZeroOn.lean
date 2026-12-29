module

public import Oka.ModuleSupport

/-!
# Vanishing on an open subspace and its image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Oka Oka.Grauert Oka.Stein.Open

variable {X : Type} [TopologicalSpace X] {A : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {M : SheafOfModules.{0} A} {U : Opens X} {W : Opens U}

theorem zeroOn_up_of_restrict (h : ZeroOn (restrict U M) W) :
    ZeroOn M (up U W) := by
  intro V i
  have hi : down U V ≤ W := fun x hx ↦ (up_mem U x).mp (i hx)
  rw [← up_down U (i.trans (up_le U))]
  intro t
  exact h hi t

end ComplexGeometry
