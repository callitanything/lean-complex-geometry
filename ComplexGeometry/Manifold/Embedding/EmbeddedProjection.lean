module

public import ComplexGeometry.Manifold.Embedding.EmbeddedAtlas
public import ComplexGeometry.LineBundle.Root.Lift

/-!
# Embedded complex submanifolds identified by a local biholomorphism
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F G : Type*} {X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]

theorem EmbeddedAtlas.exists_diffeomorph_of_projection
    {S : Set X} {T : Set Y} (A : EmbeddedAtlas F E S) (B : EmbeddedAtlas G E T)
    {π : X → Y} (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
    (e : S ≃ₜ T) (he : ∀ x, (e x).val = π x.val) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    ∃ g : S ≃ₘ^∞⟮𝓘(ℂ, F), 𝓘(ℂ, G)⟯ T, ∀ x, (g x).val = π x.val := by
  let := A.chartedSpace
  let := B.chartedSpace
  have hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, G) ∞ e := by
    apply B.contMDiff_iff.mpr
    have hh : (Subtype.val : T → Y) ∘ e = π ∘ (Subtype.val : S → X) := funext he
    rw [hh]
    exact hπ.contMDiff.comp A.contMDiff_val
  have hb : ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, F) ∞ e.symm := by
    apply A.contMDiff_iff.mpr
    apply contMDiff_of_continuous_lift hπ B.contMDiff_val
      (continuous_subtypeVal.comp e.symm.continuous)
    funext y
    simpa only [Function.comp_apply, e.apply_symm_apply] using (he (e.symm y)).symm
  exact ⟨⟨e.toEquiv, hf, hb⟩, he⟩

end ComplexGeometry
