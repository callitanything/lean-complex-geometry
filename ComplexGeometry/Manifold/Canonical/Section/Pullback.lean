module

public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
import ComplexGeometry.Manifold.Canonical.Section.PowerOperations
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import ComplexGeometry.Manifold.Canonical.Section.Power
import ComplexGeometry.Manifold.Canonical.Coordinates.Basic

/-!
# Pulling back a pluricanonical form to an open set in the model space

The determinant is taken after composing with a chart. The dependence on the point
used to index the chart cancels the transformation of the section coefficient.
This gives holomorphicity and the pullback law under a change of variable on the cover.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem contMDiffAt_jacobian [FiniteDimensional ℂ E] {f : E → E} {x : E}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f x) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (jacobian f) x := by
  let b := finBasis ℂ E
  have hd : ContDiffAt ℂ ∞ (fderiv ℂ f) x :=
    (contMDiffAt_iff_contDiffAt.mp hf).fderiv_right (by simp)
  have hv (i : Fin (finrank ℂ E)) :
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun z ↦ fderiv ℂ f z (b i)) x :=
    contMDiffAt_iff_contDiffAt.mpr (hd.clm_apply contDiffAt_const)
  have hb : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, TopForm E) ∞ (fun _ : E ↦ b.continuousDet) x :=
    contMDiffAt_const
  apply (hb.continuousAlternatingMap_apply hv).congr_of_eventuallyEq
  filter_upwards with z
  rw [Module.Basis.continuousDet_apply]
  change jacobian f z = b.det ((fderiv ℂ f z : E →ₗ[ℂ] E) ∘ b)
  rw [b.det_comp, b.det_self, mul_one]
  rfl

/-- Derivatives of the same map computed in two target charts. -/
theorem jacobian_chart_change {π : E → M} {x : E} {p q : M}
    (hπ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π x)
    (hp : π x ∈ (chartAt E p).source) (hq : π x ∈ (chartAt E q).source) :
    jacobian (chartAt E p ∘ π) x =
      transition E p q (π x) * jacobian (chartAt E q ∘ π) x := by
  let P := chartAt E p
  let Q := chartAt E q
  have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (Q ∘ π) x :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas q) hq).comp x hπ
  have hq' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ Q.symm (Q (π x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas q) (Q.map_source hq)
  have htr : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (P ∘ Q.symm) (Q (π x)) :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hp).comp_of_eq
      hq' (Q.left_inv hq)
  have heq : P ∘ π =ᶠ[𝓝 x] (P ∘ Q.symm) ∘ (Q ∘ π) := by
    filter_upwards [hπ.continuousAt.preimage_mem_nhds (Q.open_source.mem_nhds hq)] with y hy
    exact (congrArg P (Q.left_inv hy)).symm
  have hj : jacobian (P ∘ π) x = jacobian ((P ∘ Q.symm) ∘ (Q ∘ π)) x := by
    unfold jacobian
    rw [heq.fderiv_eq]
  rw [hj, jacobian_comp (htr.mdifferentiableAt (by simp)).differentiableAt
    (hc.mdifferentiableAt (by simp)).differentiableAt]
  unfold transition
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- A local biholomorphism has nonvanishing determinant in any allowed chart. -/
theorem jacobian_chart_ne_zero {π : E → M} {x : E} {p : M}
    (hπ : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π x)
    (hp : π x ∈ (chartAt E p).source) : jacobian (chartAt E p ∘ π) x ≠ 0 := by
  let P := chartAt E p
  let g : E → E := hπ.localInverse ∘ P.symm
  have hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (P ∘ π) x :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hp).comp x hπ.contMDiffAt
  have hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ g ((P ∘ π) x) :=
    hπ.contMDiffAt_localInverse.comp_of_eq
      (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (P.map_source hp))
      (P.left_inv hp)
  have he : g ∘ (P ∘ π) =ᶠ[𝓝 x] id := by
    filter_upwards [hπ.contMDiffAt.continuousAt.preimage_mem_nhds (P.open_source.mem_nhds hp),
      hπ.localInverse_eventuallyEq_left] with y hy hleft
    exact (congrArg (⇑hπ.localInverse) (P.left_inv hy)).trans hleft
  have hs : jacobian (g ∘ (P ∘ π)) x = jacobian id x := by
    unfold jacobian
    rw [he.fderiv_eq]
  rw [jacobian_comp (hg.mdifferentiableAt (by simp)).differentiableAt
    (hf.mdifferentiableAt (by simp)).differentiableAt, jacobian_id] at hs
  exact right_ne_zero_of_mul_eq_one hs

/-- The coordinate coefficient on an open subset of the model vector space.
Only points where the map lands in the target manifold charts are used. -/
def pullbackCoeff (π : E → M) (m : ℕ) (f : M → ℂ) (x : E) : ℂ :=
  f (π x) * jacobian (chartAt E (π x) ∘ π) x ^ m

variable {π : E → M} {x : E} {m : ℕ} {f : M → ℂ}

/-- Near any point one may use a single target chart to compute the pullback. -/
theorem pullbackCoeff_eq {p : M} (hπ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π x)
    (hp : π x ∈ (chartAt E p).source) :
    pullbackCoeff π m f x =
      powerCoeff E m f p (π x) * jacobian (chartAt E p ∘ π) x ^ m := by
  rw [pullbackCoeff, jacobian_chart_change hπ (mem_chart_source E (π x)) hp, mul_pow,
    powerCoeff, zpow_natCast]
  rw [← mul_assoc, mul_comm (f (π x))]

theorem differentiableOn_pullbackCoeff [FiniteDimensional ℂ E] {s : Set E}
    (hs : IsOpen s) (hπ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π s)
    (hf : f ∈ canonicalPower E M m) : DifferentiableOn ℂ (pullbackCoeff π m f) s := by
  intro x hx
  have hp := mem_chart_source E (π x)
  have hπx := hπ.contMDiffAt (hs.mem_nhds hx)
  have hπc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E (π x) ∘ π) x :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (π x)) hp).comp x hπx
  have hu := (chartAt E (π x)).open_source.mem_nhds hp
  have hc := ((mem_canonicalPower_iff.mp hf (π x)).contMDiffAt hu).comp x hπx
  have h : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (pullbackCoeff π m f) x := by
    apply (hc.mul ((contMDiffAt_jacobian hπc).pow m)).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hx, hπx.continuousAt.preimage_mem_nhds hu] with z hz hpz
    exact pullbackCoeff_eq (hπ.contMDiffAt (hs.mem_nhds hz)) hpz
  exact (h.mdifferentiableAt (by simp)).differentiableAt.differentiableWithinAt

/-- Invariance of the projection gives the full pullback equation in the model space. -/
theorem pullbackCoeff_invariant (π : E → M) (m : ℕ) (f : M → ℂ)
    {A : E → E} (hA : DifferentiableAt ℂ A x)
    (hπ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π (A x))
    (he : π ∘ A =ᶠ[𝓝 x] π) :
    pullbackCoeff π m f (A x) * jacobian A x ^ m = pullbackCoeff π m f x := by
  let P := chartAt E (π (A x))
  have hp := mem_chart_source E (π (A x))
  have hP : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (P ∘ π) (A x) :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas _) hp).comp (A x) hπ
  have hc : (P ∘ π) ∘ A =ᶠ[𝓝 x] P ∘ π :=
    he.mono fun _ hy ↦ congrArg P hy
  have hj : jacobian ((P ∘ π) ∘ A) x = jacobian (P ∘ π) x := by
    unfold jacobian
    rw [hc.fderiv_eq]
  rw [jacobian_comp (hP.mdifferentiableAt (by simp)).differentiableAt hA] at hj
  have hpt : π (A x) = π x := he.eq_of_nhds
  rw [pullbackCoeff, pullbackCoeff, mul_assoc, ← mul_pow, hj]
  simp only [P, hpt]

/-- Pullback through a local biholomorphism detects the zero set. -/
theorem pullbackCoeff_eq_zero_iff (hπ : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π x) :
    pullbackCoeff π m f x = 0 ↔ f (π x) = 0 := by
  have h := jacobian_chart_ne_zero hπ (mem_chart_source E (π x))
  exact mul_eq_zero.trans (or_iff_left (pow_ne_zero m h))

end ComplexGeometry
