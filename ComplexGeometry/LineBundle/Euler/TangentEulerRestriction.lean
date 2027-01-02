module

public import ComplexGeometry.Divisor.NormalBundle.FramedNormal
public import ComplexGeometry.Topology.EulerClass.HyperplaneEuler
import ComplexGeometry.Fibration.Adjunction.FiberNormal
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame

/-!
# Euler class of the tangent bundle along a hypersurface

A continuous frame of the normal line makes the tangent bundle a
hyperplane family with a global defining covector. Thus its Euler class
is the restriction of the class constructed from the ambient tangent
bundle.
-/

@[expose] public noncomputable section

open Function Bundle Module TauCeti
open scoped Manifold ContDiff Topology

universe u

namespace ComplexGeometry

variable {E F X M : Type u} {ι : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {i : X → M} {L : LineCocycle F X ι} (P : NormalProjection E i L)
  {r : ℕ} (hF : finrank ℂ F = r + 1) (hE : finrank ℂ E = r + 2)
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

namespace NormalProjection

omit [IsManifold 𝓘(ℂ,F) ∞ X] in
/-- The derivative as an isomorphism to the kernel of the normal covector. -/
def tangentEquivKer {s : X → ℂ} (hs : ∀ x, s x ≠ 0) (x : X) :
    TangentSpace 𝓘(ℂ,F) x ≃L[ℂ] (P.covector s x).ker :=
  ((LinearEquiv.ofInjective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x).toLinearMap (hinj x)).trans
    (LinearEquiv.ofEq _ _ (P.ker_covector hs x).symm)).toContinuousLinearEquiv

omit [IsManifold 𝓘(ℂ,F) ∞ X] in
theorem tangentEquivKer_apply {s : X → ℂ} (hs : ∀ x, s x ≠ 0) (x : X)
    (v : TangentSpace 𝓘(ℂ,F) x) :
    (P.tangentEquivKer hinj hs x v : TangentSpace 𝓘(ℂ,E) (i x)) =
      mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x v := by
  simp [tangentEquivKer]

include P hinj in
theorem tangentEuler_eq_pullback (hL : L.IsContinuouslyTrivial) :
    complexEulerClass F (TangentSpace 𝓘(ℂ,F) : X → Type u) hF =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨i, hi.continuous⟩) (2 * r + 2)
        (hyperplaneEuler E (TangentSpace 𝓘(ℂ,E) : M → Type u) hE) := by
  obtain ⟨s,hs,hc⟩ := hL
  apply hyperplaneEuler_pullback E _ hE hF ⟨i,hi.continuous⟩
    (P.covector s) (P.continuous_covector hi.continuous hs hc)
    (P.covector_ne_zero hs) (P.tangentEquivKer hinj hs)
  simp_rw [P.tangentEquivKer_apply]
  exact hi.continuous_tangentMap (by simp)

end NormalProjection

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (b : B) (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

/-- The tangent Euler class on the actual level set, with the complex
atlas supplied by a regular value. -/
theorem regularFiber_tangentEuler_eq_pullback :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    complexEulerClass F (TangentSpace 𝓘(ℂ,F) : ↥(p ⁻¹' {b}) → Type u) hF =
      TopCat.singularCohomologyMap (TopCat.ofHom
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(p ⁻¹' {b}),M))) (2 * r + 2)
        (hyperplaneEuler E (TangentSpace 𝓘(ℂ,E) : M → Type u) hE) := by
  let A := regularFiberAtlas e hp b hy
  let := A.chartedSpace
  let := A.isManifold
  apply (regularFiberNormalProjection e hp b hy).tangentEuler_eq_pullback hF hE
    A.contMDiff_val A.injective_mfderiv_val
  refine ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ ↦ ?_⟩
  change ContinuousOn (fun _ : ↥(p ⁻¹' {b}) ↦ (1 : ℂ) * 1) _
  exact continuousOn_const

end ComplexGeometry
