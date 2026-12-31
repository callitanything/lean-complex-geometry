module

public import ComplexGeometry.Fibration.DirectImage.Frame.DirectGenerator
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.RegularFiber.RegularDivision

/-!
# Evaluating a direct image line on a regular fiber

Over a curve the image of a generator cannot vanish on a whole regular
fiber. This is a pointwise statement at a single regular value. It
requires neither properness nor regularity of any other fiber.
-/

public section

open CategoryTheory Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {B M : Type} {E F ι κ : Type*}
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {A : LineCocycle ℂ B ι} {K : LineCocycle E M κ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf)

include e

/-- The evaluation section is nonzero at some point of the fiber. -/
theorem exists_ne_zero_evaluationHom_of_regular (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) :
    ∃ x, p x = b ∧ (evaluationHom hp φ.hom).val x ≠ 0 := by
  let U : Opens B := A.domain (A.indexAt b) ⊓
    ⟨(chartAt ℂ b).source, (chartAt ℂ b).open_source⟩
  have hb : b ∈ U := ⟨A.mem_domain b, mem_chart_source ℂ b⟩
  let s := A.localFrame (inf_le_left : U ≤ A.domain (A.indexAt b))
  obtain ⟨t, ht, _⟩ := exists_singleParameter_on hb (fun _ h ↦ h.2)
  by_contra! hz
  apply not_divides_directApp hp φ s t (A.localFrame_ne_zero _ ⟨b, hb⟩)
    ((ht.eq_zero_iff _).mpr rfl)
  have hsub : ∀ x, tubeProjection hp.continuous U x = ⟨b, hb⟩ →
      Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (tubeProjection hp.continuous U) x) :=
    fun x hx ↦ surjective_mfderiv_tubeProjection hp x (hd x.val (congrArg Subtype.val hx))
  apply (divides_iff_vanish_on_regular_fiber e (contMDiff_tubeProjection hp U) ht hsub
    (directApp hp φ.hom U s)).mpr
  intro x hx
  rw [directApp_apply]
  change (evaluationHom hp φ.hom).val x.val * _ = 0
  rw [hz _ (congrArg Subtype.val hx), zero_mul]

/-- Restricting the image to the fiber detects exactly whether the base
section vanishes at the given point. The open need not be a chart. -/
theorem directApp_vanish_on_regular_fiber_iff {U : Opens B} (b : U)
    (hd : ∀ x, p x = b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (s : A.sectionsOn U) :
    (∀ x, tubeProjection hp.continuous U x = b → (directApp hp φ.hom U s).val x = 0) ↔
      s.val b = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx, hn⟩ := exists_ne_zero_evaluationHom_of_regular e hp φ b.val hd
    let y := fiberToTube hp b ⟨x, hx⟩
    have hy : tubeProjection hp.continuous U y = b := tubeProjection_fiberToTube hp b _
    have he := h y hy
    rw [directApp_apply, hy] at he
    exact (mul_eq_zero.mp he).resolve_left hn
  · intro hs x hx
    rw [directApp_apply, hx, hs, mul_zero]

end ComplexGeometry.LineCocycle
