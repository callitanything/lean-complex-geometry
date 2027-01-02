module

public import Mathlib.Topology.Covering.Basic
public import TauCeti.Geometry.Manifold.Instances.NonzeroVectors
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Holomorphic projections from punctured vector spaces

The covering map has domain the open submanifold of nonzero vectors.
An extension as a function to the full model is useful for computing
derivatives in coordinates. No regularity is imposed at the puncture.
-/

public section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A holomorphic covering by the punctured model space. -/
@[expose] def HasPuncturedCover (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] [TopologicalSpace M] [ChartedSpace E M] : Prop :=
  ∃ p : {x : E // x ≠ 0} → M, IsCoveringMap p ∧ Surjective p ∧
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p

theorem exists_punctured_projection [Nontrivial E] {p : {x : E // x ≠ 0} → M}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p) (hs : Surjective p) :
    ∃ π : E → M, IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π {0}ᶜ ∧
      SurjOn π {0}ᶜ univ ∧ ∀ v : {x : E // x ≠ 0}, π v.val = p v := by
  let base := Classical.arbitrary {v : E // v ≠ 0}
  let U := chartAt E base
  have hsource (v : {v : E // v ≠ 0}) : v ∈ U.source := mem_univ v
  have htarget (x : E) (hx : x ≠ 0) : x ∈ U.target := U.map_source (hsource ⟨x, hx⟩)
  let φ : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) E {v : E // v ≠ 0} ∞ :=
    { toPartialEquiv := U.symm.toPartialEquiv
      open_source := U.open_target
      open_target := U.open_source
      contMDiffOn_toFun := contMDiffOn_chart_symm (x := base)
      contMDiffOn_invFun := contMDiffOn_chart (x := base) }
  have he (v : {v : E // v ≠ 0}) : p (φ v.val) = p v :=
    congrArg p (U.left_inv (hsource v))
  refine ⟨p ∘ φ, ?_, ?_, he⟩
  · intro x
    exact (φ.isLocalDiffeomorphAt _ _ _ (htarget x x.property)).comp _ _ (hp _)
  · intro y _
    obtain ⟨v, rfl⟩ := hs y
    exact ⟨v.val, v.property, he v⟩

/-- Continuous local lifts through a holomorphic covering are holomorphic. -/
theorem contMDiffAt_of_lift {π : E → M} {A : E → E} {x : E}
    (hπ : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π (A x))
    (hx : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π x)
    (hA : ContinuousAt A x) (he : π ∘ A =ᶠ[𝓝 x] π) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ A x := by
  have hi := hπ.contMDiffAt_localInverse.comp x (hx.congr_of_eventuallyEq he)
  apply hi.congr_of_eventuallyEq
  filter_upwards [hA.preimage_mem_nhds
    (hπ.localInverse.open_target.mem_nhds hπ.localInverse_mem_target)] with z hz
  exact (hπ.localInverse_left_inv hz).symm

end ComplexGeometry
