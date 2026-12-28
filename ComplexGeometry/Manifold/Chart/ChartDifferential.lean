module

public import ComplexGeometry.Manifold.Canonical.Section.Power
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Differentials in the preferred and fixed tangent coordinates

Use the manifold derivative for arbitrary source and target models. The
map in the preferred coordinates need not vary continuously. Transport to
charts centered at a fixed point before differentiating it.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable (F E : Type*)
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {X M : Type*}
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The linear map in preferred tangent frames at source and target. -/
abbrev modelDifferential (f : X → M) (x : X) : F →ₗ[ℂ] E :=
  (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) f x).toLinearMap

/-- Use the charts at `a` and `f a`. -/
def chartDifferential (f : X → M) (a x : X) : F →ₗ[ℂ] E :=
  (tangentCoordChange 𝓘(ℂ, E) (f x) (f a) (f x)).toLinearMap.comp
    ((modelDifferential F E f x).comp (tangentCoordChange 𝓘(ℂ, F) a x x).toLinearMap)

variable {F E}

theorem contMDiffAt_chartDifferential {f : X → M} {a : X}
    (hf : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f a) (v : F) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (fun x ↦ chartDifferential F E f a x v) a := by
  have hd := (hf.mfderiv_const (m := ∞) (by simp)).clm_apply
    (contMDiffAt_const : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (fun _ : X ↦ v) a)
  apply hd.congr_of_eventuallyEq
  have hx : ∀ᶠ x in 𝓝 a, x ∈ (chartAt F a).source :=
    (chartAt F a).open_source.mem_nhds (mem_chart_source F a)
  have hy : ∀ᶠ x in 𝓝 a, f x ∈ (chartAt E (f a)).source :=
    hf.continuousAt.eventually ((chartAt E (f a)).open_source.mem_nhds
      (mem_chart_source E (f a)))
  filter_upwards [hx, hy] with x hx hy
  rw [inTangentCoordinates_eq id f (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) f) hx hy]
  rfl

theorem tangentCoordChange_inverse {a x : X} (ha : x ∈ (chartAt F a).source) :
    (tangentCoordChange 𝓘(ℂ, F) x a x).toLinearMap.comp
      (tangentCoordChange 𝓘(ℂ, F) a x x).toLinearMap = LinearMap.id := by
  ext v
  change tangentCoordChange 𝓘(ℂ, F) x a x (tangentCoordChange 𝓘(ℂ, F) a x x v) = v
  rw [tangentCoordChange_comp (by
    simp only [extChartAt_source]
    exact ⟨⟨ha, mem_chart_source F x⟩, ha⟩)]
  exact tangentCoordChange_self (by simpa using ha)

theorem tangentCoordChange_inverse_rev {a x : X} (ha : x ∈ (chartAt F a).source) :
    (tangentCoordChange 𝓘(ℂ, F) a x x).toLinearMap.comp
      (tangentCoordChange 𝓘(ℂ, F) x a x).toLinearMap = LinearMap.id := by
  ext v
  change tangentCoordChange 𝓘(ℂ, F) a x x (tangentCoordChange 𝓘(ℂ, F) x a x v) = v
  rw [tangentCoordChange_comp (by
    simp only [extChartAt_source]
    exact ⟨⟨mem_chart_source F x, ha⟩, mem_chart_source F x⟩)]
  exact tangentCoordChange_self (by simp)

/-- The linear isomorphism taking the preferred coordinates at `x` to those at `a`. -/
def preferredToChart {a x : X} (ha : x ∈ (chartAt F a).source) : F ≃ₗ[ℂ] F :=
  LinearEquiv.ofLinearMap
    (tangentCoordChange 𝓘(ℂ, F) x a x).toLinearMap
    (tangentCoordChange 𝓘(ℂ, F) a x x).toLinearMap
    (tangentCoordChange_inverse ha) (tangentCoordChange_inverse_rev ha)

theorem det_preferredToChart {a x : X} (ha : x ∈ (chartAt F a).source) :
    LinearMap.det (preferredToChart ha).toLinearMap = transition F a x x := by
  rfl

end ComplexGeometry
