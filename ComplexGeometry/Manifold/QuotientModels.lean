module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Identifying locally diffeomorphic quotients in different models
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {𝕜 E F G H I J X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [TopologicalSpace H] [TopologicalSpace I]
  [TopologicalSpace J] [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y]
  [ChartedSpace I Y] [TopologicalSpace Z] [ChartedSpace J Z]
  {A : ModelWithCorners 𝕜 E H} {B : ModelWithCorners 𝕜 F I} {C : ModelWithCorners 𝕜 G J}
  {π : X → Y} {p : X → Z}

/-- Smoothness can be checked after a surjective local diffeomorphism. -/
theorem contMDiff_of_surjective_chart (hπ : IsLocalDiffeomorph A B ∞ π)
    (hs : Surjective π) {f : Y → Z} (h : ContMDiff A C ∞ (f ∘ π)) : ContMDiff B C ∞ f := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  have hc : ContMDiffAt B C ∞ ((f ∘ π) ∘ (hπ x).localInverse) (π x) :=
    h.contMDiffAt.comp _ (hπ x).contMDiffAt_localInverse
  apply hc.congr_of_eventuallyEq
  filter_upwards [(hπ x).localInverse_open_source.mem_nhds
    (hπ x).localInverse_mem_source] with z hz
  simp only [Function.comp_apply]
  rw [(hπ x).localInverse_right_inv hz]

/-- A common covering determines a diffeomorphism of targets if the fibres agree. -/
theorem exists_diffeomorph_of_same_fibres_models
    (hπ : IsLocalDiffeomorph A B ∞ π) (hs : Surjective π)
    (hp : IsLocalDiffeomorph A C ∞ p) (ht : Surjective p)
    (he : ∀ x y, π x = π y ↔ p x = p y) :
    ∃ e : Y ≃ₘ⟮B, C⟯ Z, e ∘ π = p := by
  classical
  obtain ⟨s, hs'⟩ := hs.hasRightInverse
  obtain ⟨t, ht'⟩ := ht.hasRightInverse
  let F : Y → Z := p ∘ s
  let G : Z → Y := π ∘ t
  have hF (x : X) : F (π x) = p x := by
    apply (he (s (π x)) x).mp
    exact hs' (π x)
  have hG (x : X) : G (p x) = π x := by
    apply (he (t (p x)) x).mpr
    exact ht' (p x)
  have hleft : LeftInverse G F := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    rw [hF, hG]
  have hright : RightInverse G F := by
    intro z
    obtain ⟨x, rfl⟩ := ht z
    rw [hG, hF]
  have hFd : ContMDiff B C ∞ F := by
    apply contMDiff_of_surjective_chart hπ hs
    have heq : F ∘ π = p := funext hF
    rw [heq]
    exact hp.contMDiff
  have hGd : ContMDiff C B ∞ G := by
    apply contMDiff_of_surjective_chart hp ht
    have heq : G ∘ p = π := funext hG
    rw [heq]
    exact hπ.contMDiff
  let e : Y ≃ₘ⟮B, C⟯ Z :=
    { toEquiv := ⟨F, G, hleft, hright⟩
      contMDiff_toFun := hFd
      contMDiff_invFun := hGd }
  exact ⟨e, funext hF⟩

end ComplexGeometry
