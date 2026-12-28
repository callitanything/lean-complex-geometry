module

public import ComplexGeometry.LineBundle.Pullback.PullbackOpen
public import ComplexGeometry.Fibration.Curve.CurveDescent

/-!
# Sections of lines pulled back from a curve

Fibrewise constancy is proved in one fixed frame around the image
point. The descended section is then tested separately in each frame.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {ι : Type*} (L : LineCocycle ℂ B ι)

variable [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

include e hp ho hs hpr hconn

/-- Restriction over an open on the base commutes with the comparison. -/
theorem bijective_pullbackOn_curve (U : Opens B) : Bijective (L.pullbackOn hp U) := by
  classical
  constructor
  · intro a b hab
    apply Subtype.ext
    funext y
    obtain ⟨x, hx⟩ := hs y.val
    let z : fibreTube hp.continuous U := ⟨x, by change p x ∈ U; rw [hx]; exact y.property⟩
    have hz : tubeProjection hp.continuous U z = y := Subtype.ext hx
    have h := congrFun (congrArg Subtype.val hab) z
    simpa only [pullbackOn_apply, hz] using h
  · intro s
    let f : M → ℂ := Function.extend (Subtype.val : fibreTube hp.continuous U → M) s.val (fun _ ↦ 0)
    have hfs : f ∘ (Subtype.val : fibreTube hp.continuous U → M) = s.val := by
      funext z
      exact Subtype.val_injective.extend_apply s.val (fun _ ↦ 0) z
    have hf := (mem_sectionsOn_iff_coeff (L.pullback hp)).mp (hfs ▸ s.property)
    have hconst : ∀ x y, p x ∈ U → p x = p y → f x = f y := by
      intro x y hx hxy
      let i := L.indexAt (p x)
      have hi : p x ∈ L.domain i := L.mem_domain (p x)
      have h := eq_of_same_fibre_curve e hp ho hpr hconn
        (U.isOpen.inter (L.domain i).isOpen) (hf i) (show p x ∈ (U : Set B) ∩ L.domain i from ⟨hx, hi⟩) hxy
      have hx' : (L.pullback hp).coeff f i x = f x := by
        exact (L.pullback hp).coeff_indexAt f x
      have hy' : (L.pullback hp).coeff f i y = f y := by
        have hh : (L.pullback hp).indexAt y = i := by
          change L.indexAt (p y) = L.indexAt (p x)
          rw [← hxy]
        rw [← hh]
        exact (L.pullback hp).coeff_indexAt f y
      rw [hx', hy'] at h
      exact h
    let g : B → ℂ := fun b ↦ f (Classical.choose (hs b))
    have hg : ∀ x, p x ∈ U → g (p x) = f x := by
      intro x hx
      exact (hconst x (Classical.choose (hs (p x))) hx
        (Classical.choose_spec (hs (p x))).symm).symm
    have hgm : g ∘ (Subtype.val : U → B) ∈ L.sectionsOn U := by
      apply (L.mem_sectionsOn_iff_coeff).mpr
      intro i
      apply (contMDiffOn_comp_curve_iff e hp ho hs (U.isOpen.inter (L.domain i).isOpen)).mp
      apply (hf i).congr
      intro x hx
      change L.coeff g i (p x) = (L.pullback hp).coeff f i x
      simp only [coeff, pullback]
      rw [hg x hx.1]
      rfl
    refine ⟨⟨g ∘ Subtype.val, hgm⟩, ?_⟩
    apply Subtype.ext
    funext z
    change g (p z.val) = s.val z
    rw [hg z.val z.property]
    exact Subtype.val_injective.extend_apply s.val (fun _ ↦ 0) z

/-- Global form of the comparison, allowing a disconnected base. -/
theorem bijective_pullbackSections_curve : Bijective (L.pullbackSections hp) := by
  classical
  constructor
  · exact L.pullbackSections_injective hp hs
  · intro s
    let t : (L.pullback hp).sectionsOn ⊤ := (L.pullback hp).toOpen ⊤ s
    obtain ⟨u, hu⟩ := (bijective_pullbackOn_curve e hp L ho hs hpr hconn ⊤).surjective t
    let g : B → ℂ := fun x ↦ u.val ⟨x, Opens.mem_top x⟩
    have hg : g ∈ L.sections := by
      apply L.mem_sections_of_locally
      intro x
      refine ⟨⊤, Opens.mem_top x, ?_⟩
      exact u.property
    refine ⟨⟨g, hg⟩, ?_⟩
    apply Subtype.ext
    funext x
    have hh := congrFun (congrArg Subtype.val hu) ⟨x, by trivial⟩
    exact hh

end ComplexGeometry.LineCocycle
