module

public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# Holomorphicity of a velocity multiplied by a function or mapped by a differential
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x : X} {V : X → E}

theorem IsHolomorphicVectorFieldAt.smul {f : X → ℂ} (h : IsHolomorphicVectorFieldAt V x)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) :
    IsHolomorphicVectorFieldAt (fun y ↦ f y • V y) x := by
  unfold IsHolomorphicVectorFieldAt at *
  apply (hf.smul h).congr_of_eventuallyEq
  filter_upwards [] with y
  exact (tangentCoordChange 𝓘(ℂ,E) y x y).map_smul (f y) (V y)

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y] {p : X → Y}

theorem IsHolomorphicVectorFieldAt.differential (h : IsHolomorphicVectorFieldAt V x)
    (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ (fun y ↦ tangentCoordChange 𝓘(ℂ,F) (p y) (p x) (p y)
      (modelDifferential E F p y (V y))) x := by
  have hd := (hp.mfderiv_const (m := ∞) (by simp)).clm_apply
    (show ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartVelocity V x) x from h)
  apply hd.congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x),
    hp.continuousAt.eventually ((chartAt F (p x)).open_source.mem_nhds
      (mem_chart_source F (p x)))] with y hy hz
  rw [inTangentCoordinates_eq id p (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) p) hy hz]
  have he : tangentCoordChange 𝓘(ℂ,E) x y y (chartVelocity V x y) = V y :=
    (preferredToChart hy).symm_apply_apply (V y)
  exact congrArg (fun v : E ↦ tangentCoordChange 𝓘(ℂ,F) (p y) (p x) (p y)
    (modelDifferential E F p y v)) he.symm

end ComplexGeometry
