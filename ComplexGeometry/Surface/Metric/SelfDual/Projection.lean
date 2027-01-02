module

import ComplexGeometry.Surface.Metric.SelfDual.Orientation
import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Potential
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Period.Pointwise.Volume
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
import ComplexGeometry.Surface.Metric.SelfDual.Invariant

/-!
# Nonexactness of the projected form
-/

@[expose] public noncomputable section

open ComplexGeometry TauCeti Module Complex ComplexGeometry.SurfaceAnalysis.Pointwise Bundle
open scoped RealInnerProductSpace Manifold ContDiff TauCeti.ComplexManifold
namespace ComplexGeometry.SurfaceAnalysis.Hodge
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 810000

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "J" => SmoothAlmostComplexStructure.ofComplexManifold E M

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

theorem not_exact_projection [Subsingleton (holomorphicCohomology E M 1)]
    [Nonempty M] [CompactSpace M]
    (h : finrank ℂ E = 2)
    (hg : ∀ (x : M) (v w : TangentSpace R x), ⟪J x v,J x w⟫ = ⟪v,w⟫)
    (η : SmoothForm R M ℝ 1) :
    let δ := mextDeriv η.val - ((J).kahlerTwoForm hg).val
    RoughForm.hodgeStar (surfaceOrientation E M h) (show 2 + 2 = 4 by rfl) δ ≠ -δ := by
  intro δ ha
  have hall (x : M) :
      Invariant (E:=E) (mextDeriv η.val x) ∧
        ∃ v : E, 0 < mextDeriv η.val x ![v, I • v] := by
    obtain ⟨e,he,h₀,h₂⟩ := (compatible h hg).exists_frame x
    have hh := congrFun ha x
    rw [RoughForm.hodgeStar_apply] at hh
    simp only [δ, Pi.neg_apply, Pi.sub_apply, SmoothAlmostComplexStructure.kahlerTwoForm_apply] at hh
    let _ := (surfaceOrientation E M h).fact_finrank_tangentSpace x
    have hm := invariant_positive h₀ h₂ he (mextDeriv η.val x) hh
    have hs (v : E) : (J).almostComplexStructureAt x v = I • v := by
      rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E:=E) (M:=M) x v
    refine ⟨?_,?_⟩
    · intro v w
      rw [← hs v, ← hs w]
      exact hm.1 v w
    · obtain ⟨v,hv⟩ := hm.2
      refine ⟨v,?_⟩
      rw [← hs]
      exact hv
  obtain ⟨x,hx⟩ := Primitive.nonpos_point (η:=η) (fun x ↦ (hall x).1)
  obtain ⟨v,hv⟩ := (hall x).2
  exact hv.not_ge (hx v)

end ComplexGeometry.SurfaceAnalysis.Hodge
