module

public import ComplexGeometry.Fibration.FibreCover.ComponentFibreDegree
public import ComplexGeometry.Manifold.Derivative.LocalInverseCharts

/-!
# Local biholomorphy of the restriction on the entire fibre

No connectedness of either level set is needed.
-/

public section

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

theorem injective_mfderiv_componentFibreBase
    (x : ↥((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c})) :
    let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    letI := A.isManifold
    let C := componentFibreAtlas e hp hd c a
    letI := C.chartedSpace
    letI := C.isManifold
    Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (componentFibreBase hp c a) x) := by
  let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let C := componentFibreAtlas e hp hd c a
  let := C.chartedSpace
  let := C.isManifold
  have hcomp : Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E)
      (fibreToTube hp c ∘ componentFibreBase hp c a) x) := by
    change Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (a.componentBase ∘ Subtype.val) x)
    rw [mfderiv_comp x ((a.isLocalDiffeomorph_componentBase x.val).mdifferentiableAt (by simp))
      ((C.contMDiff_val x).mdifferentiableAt (by simp))]
    exact ((a.isLocalDiffeomorph_componentBase x.val).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (C.injective_mfderiv_val x)
  rw [mfderiv_comp x ((contMDiff_fibreToTube hp c A.contMDiff_val _).mdifferentiableAt (by simp))
    ((contMDiff_componentFibreBase e hp hd c a x).mdifferentiableAt (by simp))] at hcomp
  exact fun u v h ↦ hcomp (congrArg (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) (fibreToTube hp c) (componentFibreBase hp c a x)) h)

theorem isLocalDiffeomorph_componentFibreBase :
    let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    letI := A.isManifold
    let C := componentFibreAtlas e hp hd c a
    letI := C.chartedSpace
    letI := C.isManifold
    IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ (componentFibreBase hp c a) := by
  let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let C := componentFibreAtlas e hp hd c a
  let := C.chartedSpace
  let := C.isManifold
  exact isLocalDiffeomorph_of_injective_mfderiv (contMDiff_componentFibreBase e hp hd c a)
    (injective_mfderiv_componentFibreBase e hp hd c a)

variable [T2Space M] [ConnectedSpace (fibreTube hp.continuous U)]

include e hd in
theorem isProperMap_componentFibreBase : IsProperMap (componentFibreBase hp c a) := by
  let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let C := componentFibreAtlas e hp hd c a
  let := C.chartedSpace
  let := C.isManifold
  apply isProperMap_of_constant_card (d := Nat.card a.componentGroup)
    (isLocalDiffeomorph_componentFibreBase e hp hd c a).isLocalHomeomorph
  · exact Nat.card_pos
  · exact card_fibre_componentFibreBase hp c a

include e hd in
theorem isCoveringMap_componentFibreBase : IsCoveringMap (componentFibreBase hp c a) := by
  let A := regularFibreAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let C := componentFibreAtlas e hp hd c a
  let := C.chartedSpace
  let := C.isManifold
  apply isCoveringMap_of_constant_card (d := Nat.card a.componentGroup)
    (isLocalDiffeomorph_componentFibreBase e hp hd c a).isLocalHomeomorph
  · exact Nat.card_pos
  · exact card_fibre_componentFibreBase hp c a

end ComplexGeometry
