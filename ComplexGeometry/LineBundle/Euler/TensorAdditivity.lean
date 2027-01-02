module

import ComplexGeometry.LineBundle.Euler.TensorEuler
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
public import ComplexGeometry.LineBundle.Euler.LineEulerClass
public import ComplexGeometry.LineBundle.Section.Operations

/-!
# Additivity of the Euler class of complex line cocycles
-/

public section

open TauCeti Module
open scoped Manifold ContDiff TensorProduct

namespace ComplexGeometry.LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι)
  (K : LineCocycle E M κ)

theorem eulerClass_tensor :
    (L.tensor K).eulerClass = L.eulerClass + K.eulerClass := by
  let _ (x : M) : TopologicalSpace (L.bundleCore.Fiber x ⊗[ℂ] K.bundleCore.Fiber x) :=
    moduleTopology ℂ _
  have (x : M) : IsModuleTopology ℂ (L.bundleCore.Fiber x ⊗[ℂ] K.bundleCore.Fiber x) :=
    ⟨rfl⟩
  rw [L.eulerClass_tensor_eq_firstChernClass K,
    firstChernClass_tensorProduct_eq_add (finrank_self ℂ) (finrank_self ℂ),
    L.eulerClass_eq_firstChernClass, K.eulerClass_eq_firstChernClass]

end ComplexGeometry.LineCocycle
