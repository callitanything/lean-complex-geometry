module

public import ComplexGeometry.Sheaf.HolomorphicDeRham.Coordinates
import ComplexGeometry.Surface.OneForm.DeRham.LocalPrimitive

/-!
# Expanding holomorphic one-forms in the coordinate covectors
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
  {I : Type} [Fintype I] (e : Basis I ℂ E)
  {a : X}

theorem coefficient_ext (h : U ≤ chartOpen E a) {s t : sections E U}
    (he : ∀ i, coefficient e h i s = coefficient e h i t) : s = t := by
  apply Subtype.ext
  funext y
  suffices hq : chartCovector (representative s.val) a y.val =
      chartCovector (representative t.val) a y.val by
    have hs := chartCovector_injective (a := a) (h y.property) hq
    rwa [representative_apply _ y.property,representative_apply _ y.property] at hs
  ext v
  have ha (i : I) :
      chartCovector (representative s.val) a y.val (e i) =
        chartCovector (representative t.val) a y.val (e i) := by
    simp only [chartCovector, representative_apply _ y.property]
    exact congrArg (fun f : HolomorphicFunction E U ↦ f y) (he i)
  rw [← e.sum_repr v]
  simp only [map_sum,map_smul,ha]

variable [FiniteDimensional ℂ E]

theorem coefficient_expansion (h : U ≤ chartOpen E a) (f : I → HolomorphicFunction E U)
    (i : I) : coefficient e h i (∑ j, f j • restrict h (frame e a j)) = f i := by
  classical
  simp [map_sum,coefficient_smul,coefficient_frame]

theorem expansion (h : U ≤ chartOpen E a) (s : sections E U) :
    (∑ j, coefficient e h j s • restrict h (frame e a j)) = s :=
  coefficient_ext e h fun i ↦ coefficient_expansion e h _ i

/-- A frame gives an equivalence on every smaller open, even when
the smaller open omits the original chart center. -/
def expansionEquiv (h : U ≤ chartOpen E a) :
    (I → HolomorphicFunction E U) ≃ₗ[HolomorphicFunction E U] sections E U :=
  LinearEquiv.symm (show sections E U ≃ₗ[HolomorphicFunction E U]
      (I → HolomorphicFunction E U) from
    { toFun := fun s i ↦ coefficient e h i s
      invFun := fun f ↦ ∑ j, f j • restrict h (frame e a j)
      right_inv := fun f ↦ funext (coefficient_expansion e h f)
      left_inv := expansion e h
      map_add' := fun s t ↦ funext fun i ↦ map_add (coefficient e h i) s t
      map_smul' := fun c s ↦ funext fun i ↦ coefficient_smul e h i c s })

end ComplexGeometry.HolomorphicDeRham
