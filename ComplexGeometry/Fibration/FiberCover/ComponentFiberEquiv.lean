module

import ComplexGeometry.Fibration.Canonical.Restriction.RegularFiberComponent
import ComplexGeometry.LineBundle.Root.Lift
public import ComplexGeometry.Manifold.Canonical.Cover.ComponentSubmersion
public import ComplexGeometry.Fibration.FiberCover.FiberRoot
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection

/-!
# The fiber of a fixed component as a holomorphic cover
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {M B : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D) {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

variable {U : Opens B} (c : U)
  {n : ℕ} {s : canonicalPower E (fiberTube hp.continuous U) n}
  {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- Complex charts on the level set of the composite submersion. -/
def componentFiberAtlas : EmbeddedAtlas F E ((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c}) :=
  regularFiberAtlas e (contMDiff_componentProjection hp a) c
    (fun x _ ↦ surjective_mfderiv_componentProjection hp hd a x)

/-- The indicated fiber projects onto the original level set. -/
def componentFiberBase (x : ↥((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c})) : ↥(p ⁻¹' {c.val}) :=
  ⟨(a.componentBase x.val).val, congrArg Subtype.val x.property⟩

theorem contMDiff_componentFiberBase :
    let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    let C := componentFiberAtlas e hp hd c a
    letI := C.chartedSpace
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (componentFiberBase hp c a) := by
  let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
  let C := componentFiberAtlas e hp hd c a
  let := C.chartedSpace
  apply A.contMDiff_iff.mpr
  exact contMDiff_subtypeVal.comp ((a.isLocalDiffeomorph_componentBase.contMDiff).comp C.contMDiff_val)

variable [T2Space M] [ConnectedSpace (fiberTube hp.continuous U)]
  [ConnectedSpace ↥(p ⁻¹' {c.val})]

include a in
theorem exists_componentFiberEquiv
    (hconn : IsPreconnected ((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c})) :
    let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    letI := A.isManifold
    let C := componentFiberAtlas e hp hd c a
    letI := C.chartedSpace
    letI := C.isManifold
    ∃ z : CanonicalRoot.FiberRoot e (contMDiff_fiberToTube hp c A.contMDiff_val) (contMDiff_tubeProjection hp U)
      (tubeProjection_fiberToTube hp c)
      (fun x ↦ injective_mfderiv_fiberToTube hp c A.contMDiff_val x (A.injective_mfderiv_val x))
      (fun x ↦ surjective_mfderiv_tubeProjection hp _ (hd x.val)) s hn hs,
      z.componentGroup = a.componentGroup ∧
      ∃ g : z.component ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ ↥((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c}),
        ∀ y, componentFiberBase hp c a (g y) = z.componentBase y := by
  let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let C := componentFiberAtlas e hp hd c a
  let := C.chartedSpace
  let := C.isManifold
  obtain ⟨z, hz, g, hg, hgsm⟩ := exists_regularFiber_component e hp hd c a hconn
  have hforward : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ g := C.contMDiff_iff.mpr hgsm
  have hbase : z.componentBase ∘ g.symm = componentFiberBase hp c a := by
    funext x
    apply Subtype.ext
    simpa [componentFiberBase] using (hg (g.symm x)).symm
  have hback : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ g.symm :=
    contMDiff_of_continuous_lift (z.isLocalDiffeomorph_componentBase)
      (contMDiff_componentFiberBase e hp hd c a) g.symm.continuous hbase
  refine ⟨z, hz, ⟨g.toEquiv, hforward, hback⟩, ?_⟩
  intro y
  apply Subtype.ext
  exact hg y

end ComplexGeometry
