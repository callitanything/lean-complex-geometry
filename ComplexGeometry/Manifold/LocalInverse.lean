module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local inverses in holomorphic coordinates

The source and target model spaces can be different. The chart version
will be used for the local normal form of a holomorphic submersion.
-/

public section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F E M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem isLocalDiffeomorphAt_of_bijective_fderiv [FiniteDimensional ℂ E]
    {f : E → F} {x : E} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℂ ∞ f y) (h : Bijective (fderiv ℂ f x)) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f x := by
  let : FiniteDimensional ℂ F := LinearMap.finiteDimensional_of_surjective
    (fderiv ℂ f x).toLinearMap (LinearMap.range_eq_top.mpr h.2)
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let A : E ≃L[ℂ] F := (LinearEquiv.ofBijective (fderiv ℂ f x).toLinearMap h).toContinuousLinearEquiv
  have hA : (A : E →L[ℂ] F) = fderiv ℂ f x := rfl
  have hx := hf.self_of_nhds
  have hd : HasFDerivAt f (A : E →L[ℂ] F) x := by
    rw [hA]
    exact (hx.differentiableAt (by simp)).hasFDerivAt
  have hinv : ∀ᶠ y in 𝓝 x, (fderiv ℂ f y).IsInvertible := by
    apply (hx.continuousAt_fderiv (by simp)).tendsto.eventually
    rw [← hA]
    exact ContinuousLinearMap.isInvertible_equiv.eventually_nhds
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp (hf.and hinv)
  let p := hx.toOpenPartialHomeomorph f hd (by simp)
  let q := p.restrOpen U hUopen
  have hxq : x ∈ q.source := ⟨hx.mem_toOpenPartialHomeomorph_source hd (by simp), hxU⟩
  let Φ : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) E F ∞ :=
    { toPartialEquiv := q.toPartialEquiv
      open_source := q.open_source
      open_target := q.open_target
      contMDiffOn_toFun := by
        intro y hy
        exact ((hU hy.2).1.contMDiffAt).contMDiffWithinAt
      contMDiffOn_invFun := by
        intro z hz
        have hy : q.symm z ∈ U := (q.map_target hz).2
        obtain ⟨A', hA'⟩ := (hU hy).2
        have hd' : HasFDerivAt q (A' : E →L[ℂ] F) (q.symm z) := by
          rw [hA']
          exact ((hU hy).1.differentiableAt (by simp)).hasFDerivAt
        exact (q.contDiffAt_symm hz hd' (hU hy).1).contMDiffAt.contMDiffWithinAt }
  exact Φ.isLocalDiffeomorphAt _ _ _ hxq

theorem isLocalDiffeomorphAt_chartAt [IsManifold 𝓘(ℂ, E) ∞ M] {x y : M}
    (hy : y ∈ (chartAt E x).source) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E x) y := by
  let φ : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) M E ∞ :=
    { toPartialEquiv := (chartAt E x).toPartialEquiv
      open_source := (chartAt E x).open_source
      open_target := (chartAt E x).open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  exact φ.isLocalDiffeomorphAt _ _ _ hy

end ComplexGeometry
