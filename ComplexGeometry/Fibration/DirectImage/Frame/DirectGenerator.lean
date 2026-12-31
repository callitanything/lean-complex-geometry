module

public import ComplexGeometry.Fibration.DirectImage.App
public import ComplexGeometry.LineBundle.Section.ScalarSection

/-!
# A direct image generator has no whole fiber factor

The inverse map is linear over holomorphic functions on the base,
so divisibility by a scalar pullback descends to the base section.
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F ι κ : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  {A : LineCocycle F B ι} {K : LineCocycle E M κ}

variable (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj K.moduleSheaf) {U : Opens B} (s : A.sectionsOn U)
  (t : HolomorphicFunction F U)

theorem directApp_divides_iff :
    DividesSection (scalarSection t) s ↔
      DividesSection (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t))
        (directApp hp φ.hom U s) := by
  rw [scalarSection_divides_iff, scalarSection_divides_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨directApp hp φ.hom U w, ?_⟩
    rw [hw, directApp_smul]
  · rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := (bijective_directApp_of_iso hp φ U).surjective v
    refine ⟨w, ?_⟩
    apply (bijective_directApp_of_iso hp φ U).injective
    rw [directApp_smul, hw, ← hv]

theorem not_divides_directApp {b : U} (hs : s.val b ≠ 0) (ht : t b = 0) :
    ¬ DividesSection (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t))
      (directApp hp φ.hom U s) := by
  intro h
  obtain ⟨w, hw⟩ := scalarSection_divides_iff.mp ((directApp_divides_iff hp φ s t).mpr h)
  have he := congrFun (congrArg Subtype.val hw) b
  simp [ht] at he
  exact hs he

end ComplexGeometry.LineCocycle
