module

public import ComplexGeometry.Fibration.Canonical.Restriction.RegularFibreComponent
public import ComplexGeometry.LineBundle.Root.Lift
public import ComplexGeometry.Manifold.Canonical.Cover.ComponentSubmersion

/-!
# The fibre of a fixed component as a holomorphic cover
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
  {n : ℕ} {s : canonicalPower E (fibreTube hp.continuous U) n}
  {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- Complex charts on the level set of the composite submersion. -/
def componentFibreAtlas : EmbeddedAtlas F E ((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c}) :=
  regularFibreAtlas e (contMDiff_componentProjection hp a) c
    (fun x _ ↦ surjective_mfderiv_componentProjection hp hd a x)

/-- The indicated fibre projects onto the original level set. -/
def componentFibreBase (x : ↥((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c})) : ↥(p ⁻¹' {c.val}) :=
  ⟨(a.componentBase x.val).val, congrArg Subtype.val x.property⟩

theorem contMDiff_componentFibreBase :
    let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    let C := componentFibreAtlas e hp hd c a
    letI := C.chartedSpace
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (componentFibreBase hp c a) := by
  let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
  let C := componentFibreAtlas e hp hd c a
  let := C.chartedSpace
  apply A.contMDiff_iff.mpr
  exact contMDiff_subtypeVal.comp ((a.isLocalDiffeomorph_componentBase.contMDiff).comp C.contMDiff_val)

variable [T2Space M] [ConnectedSpace (fibreTube hp.continuous U)]
  [ConnectedSpace ↥(p ⁻¹' {c.val})]

include a in
theorem exists_componentFibreEquiv
    (hconn : IsPreconnected ((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c})) :
    let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    letI := A.isManifold
    let C := componentFibreAtlas e hp hd c a
    letI := C.chartedSpace
    letI := C.isManifold
    ∃ z : CanonicalRoot.FibreRoot e (contMDiff_fibreToTube hp c A.contMDiff_val) (contMDiff_tubeProjection hp U)
      (tubeProjection_fibreToTube hp c)
      (fun x ↦ injective_mfderiv_fibreToTube hp c A.contMDiff_val x (A.injective_mfderiv_val x))
      (fun x ↦ surjective_mfderiv_tubeProjection hp _ (hd x.val)) s hn hs,
      z.componentGroup = a.componentGroup ∧
      ∃ g : z.component ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ ↥((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c}),
        ∀ y, componentFibreBase hp c a (g y) = z.componentBase y := by
  let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let C := componentFibreAtlas e hp hd c a
  let := C.chartedSpace
  let := C.isManifold
  obtain ⟨z, hz, g, hg, hgsm⟩ := exists_regularFibre_component e hp hd c a hconn
  have hforward : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ g := C.contMDiff_iff.mpr hgsm
  have hbase : z.componentBase ∘ g.symm = componentFibreBase hp c a := by
    funext x
    apply Subtype.ext
    simpa [componentFibreBase] using (hg (g.symm x)).symm
  have hback : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ g.symm :=
    contMDiff_of_continuous_lift (z.isLocalDiffeomorph_componentBase)
      (contMDiff_componentFibreBase e hp hd c a) g.symm.continuous hbase
  refine ⟨z, hz, ⟨g.toEquiv, hforward, hback⟩, ?_⟩
  intro y
  apply Subtype.ext
  exact hg y

end ComplexGeometry
