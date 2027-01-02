module

import ComplexGeometry.LineBundle.Section.DenseRestriction
import ComplexGeometry.Sheaf.Module.Frame.FrameCoefficient
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Dense restriction in a framed module
-/

public section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {s : onOpen N U}

theorem IsFrame.injective_restrict_of_dense (hs : IsFrame N s)
    (i : V ≤ U) (hd : Dense {x : U | x.val ∈ V}) :
    Function.Injective (HolomorphicModule.restrict N i) := by
  intro v w h
  apply (hs.coeff le_rfl).injective
  apply injective_holomorphicRestrict_of_dense i hd
  rw [← hs.coeff_restrict le_rfl i v, ← hs.coeff_restrict le_rfl i w, h]

theorem IsFrame.injective_restrict_inf (hs : IsFrame N s) (hd : Dense (V : Set X)) :
    Function.Injective (HolomorphicModule.restrict N (inf_le_left : U ⊓ V ≤ U)) := by
  apply hs.injective_restrict_of_dense
  have he := hd.preimage U.isOpen.isOpenMap_subtypeVal
  convert he using 1
  ext x
  simp

end HolomorphicModule

end ComplexGeometry
