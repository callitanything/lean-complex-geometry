module

import ComplexGeometry.Surface.LinePair.Section.Vanishing
public import ComplexGeometry.Surface.Metric.Adjoint.Perturbation
import ComplexGeometry.Surface.Metric.SelfDual.Orientation
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.Surface.LinePair.Section.Bundle
import ComplexGeometry.Manifold.Hermitian.Existence
import ComplexGeometry.Surface.LinePair.Equation.Alternative
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Nonvanishing of the rows
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Complex
open scoped Manifold ContDiff TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise
namespace ComplexGeometry.SurfaceAnalysis.Twist

set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "D" => 𝓘(ℝ,E)
local notation "J₀" => SmoothAlmostComplexStructure.ofComplexManifold E M

open Filter Set ComplexGeometry.SurfaceAnalysis.Potentials SmoothForm
open scoped Topology
local notation "Zf" => C^∞⟮D, M; 𝓘(ℝ,ℂ), ℂ⟯
local notation "L1" => SmoothForm D M ℝ 1
local notation "L2" => SmoothForm D M ℝ 2
local notation "R" => SmoothAlmostComplexStructure.covectorComplexStructure J₀

local notation "V₂" => Fin 2 → Zf
local notation "A₂" => Fin 2 → Fin 2 → L1
local notation "L3" => SmoothForm D M ℝ 3
local notation "L4" => SmoothForm D M ℝ 4

open ComplexGeometry ComplexGeometry.SurfaceAnalysis.Primitive
local notation "CM" => 𝓘(ℂ,E)

local notation "M₂" => Fin 2 → V₂

variable {ι : Type} [T2Space M] [CompactSpace M] [ConnectedSpace M]

open ComplexGeometry.SurfaceAnalysis.Hodge ComplexGeometry.SurfaceAnalysis.Adjoint
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

omit [ConnectedSpace M] in
theorem rows_nonzero (h : finrank ℂ E = 2) {G : M → M₂}
    {L K : LineCocycle E M ι} (hk : Perturbed E M)
    (hd : ∀ x, ∀ᶠ y in 𝓝 x, isUnitDet (G x) y)
    (h₀ : RowFrames L G 0) (h₁ : RowFrames K G 1)
    (z₀ : Subsingleton L.sections) (z₁ : Subsingleton K.sections)
    (w₀ : Subsingleton (L.homLine (canonicalLine E M)).sections)
    (w₁ : Subsingleton (K.homLine (canonicalLine E M)).sections) : False := by
  obtain ⟨A,hA,hG⟩ := of_rowFrames hd h₀ h₁
  obtain ⟨g,hg⟩ := hermitian (E:=E) (M:=M)
  let : RiemannianBundle (fun x : M ↦ TangentSpace D x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle D ∞ E (fun x : M ↦ TangentSpace D x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hj : ∀ (x : M) (v w : TangentSpace D x), ⟪J₀ x v,J₀ x w⟫ = ⟪v,w⟫ := hg
  rcases alternative (compatible h hj) h hA (hk g (surfaceOrientation E M h)) with
      ⟨f,hf,hc⟩ | ⟨γ,hγ,ha,hc⟩
  · exact hf (vanish_parallel h₀ h₁ hG z₀ z₁ hc)
  · exact hγ (vanish_dual (Module.finBasisOfFinrankEq ℂ E h) h₀ h₁ hG hA w₀ w₁ ha hc)

end ComplexGeometry.SurfaceAnalysis.Twist
