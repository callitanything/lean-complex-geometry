module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local identifications of quotients on an open set

Agreement of the fiber relations on an open set suffices to compare the
open images by a partial diffeomorphism.
-/

public section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {𝕜 E F G H I J X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [TopologicalSpace H] [TopologicalSpace I]
  [TopologicalSpace J] [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y]
  [ChartedSpace I Y] [TopologicalSpace Z] [ChartedSpace J Z]
  {A : ModelWithCorners 𝕜 E H} {B : ModelWithCorners 𝕜 F I} {C : ModelWithCorners 𝕜 G J}
  {π : X → Y} {p : X → Z} {s : Set X} {n : ℕ∞ω}

private theorem isOpen_image_of_localDiffeomorphOn
    (hπ : IsLocalDiffeomorphOn A B n π s) (hs : IsOpen s) : IsOpen (π '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, hxe, heq⟩ := hπ.isLocalHomeomorphOn x hx
  have ho : IsOpen (π '' (e.source ∩ s)) := by
    rw [heq]
    exact e.isOpen_image_of_subset_source (e.open_source.inter hs) inter_subset_left
  exact Filter.mem_of_superset (ho.mem_nhds ⟨x, ⟨hxe, hx⟩, rfl⟩)
    (image_mono inter_subset_right)

/-- Descend differentiability over the open part on which the presentation
map is locally invertible. -/
theorem contMDiffOn_of_comp_local
    (hπ : IsLocalDiffeomorphOn A B n π s)
    (hs : IsOpen s) {f : Y → Z} (h : ContMDiffOn A C n (f ∘ π) s) :
    ContMDiffOn B C n f (π '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  have hπx := hπ ⟨x, hx⟩
  have hd := (h.contMDiffAt (hs.mem_nhds hx)).comp_of_eq
    hπx.contMDiffAt_localInverse
    (hπx.localInverse_left_inv hπx.localInverse_mem_target)
  apply ContMDiffAt.contMDiffWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [hπx.localInverse_open_source.mem_nhds hπx.localInverse_mem_source]
    with z hz
  simp only [comp_apply, hπx.localInverse_right_inv hz]

theorem exists_partialDiffeomorph_of_same_fibers_on
    (hπ : ∀ x ∈ s, IsLocalDiffeomorphAt A B n π x)
    (hp : ∀ x ∈ s, IsLocalDiffeomorphAt A C n p x)
    (hs : IsOpen s) (hs₀ : s.Nonempty)
    (he : ∀ x ∈ s, ∀ y ∈ s, π x = π y ↔ p x = p y) :
    ∃ e : PartialDiffeomorph B C Y Z n, e.source = π '' s ∧ e.target = p '' s ∧
      ∀ x ∈ s, e (π x) = p x := by
  have : Nonempty X := hs₀.to_type
  let F : Y → Z := p ∘ invFunOn π s
  let G' : Z → Y := π ∘ invFunOn p s
  have hF (x : X) (hx : x ∈ s) : F (π x) = p x := by
    have h := invFunOn_pos (f := π) (s := s) ⟨x, hx, rfl⟩
    exact (he _ h.1 x hx).mp h.2
  have hG (x : X) (hx : x ∈ s) : G' (p x) = π x := by
    have h := invFunOn_pos (f := p) (s := s) ⟨x, hx, rfl⟩
    exact (he _ h.1 x hx).mpr h.2
  let e : PartialDiffeomorph B C Y Z n :=
    { toPartialEquiv :=
        { toFun := F
          invFun := G'
          source := π '' s
          target := p '' s
          map_source' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, (hF x hx).symm⟩
          map_target' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, (hG x hx).symm⟩
          left_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hF x hx, hG x hx]
          right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hG x hx, hF x hx] }
      open_source := isOpen_image_of_localDiffeomorphOn (fun x ↦ hπ x x.property) hs
      open_target := isOpen_image_of_localDiffeomorphOn (fun x ↦ hp x x.property) hs
      contMDiffOn_toFun := contMDiffOn_of_comp_local (fun x ↦ hπ x x.property) hs
        ((show IsLocalDiffeomorphOn A C n p s from fun x ↦ hp x x.property).contMDiffOn.congr (fun x hx ↦ hF x hx))
      contMDiffOn_invFun := contMDiffOn_of_comp_local (fun x ↦ hp x x.property) hs
        ((show IsLocalDiffeomorphOn A B n π s from fun x ↦ hπ x x.property).contMDiffOn.congr (fun x hx ↦ hG x hx)) }
  exact ⟨e, rfl, rfl, hF⟩

/-- Descent of smoothness through an open part of a local diffeomorphism. -/
theorem contMDiffOn_of_comp_chart (hπ : IsLocalDiffeomorph A B n π)
    (hs : IsOpen s) {f : Y → Z} (h : ContMDiffOn A C n (f ∘ π) s) :
    ContMDiffOn B C n f (π '' s) :=
  contMDiffOn_of_comp_local (fun x ↦ hπ x) hs h

/-- Descent of two local diffeomorphisms with common fibers over the same
nonempty open subset of their domain. -/
theorem exists_partialDiffeomorph_of_same_fibers
    (hπ : IsLocalDiffeomorph A B n π) (hp : IsLocalDiffeomorph A C n p)
    (hs : IsOpen s) (hs₀ : s.Nonempty)
    (he : ∀ x ∈ s, ∀ y ∈ s, π x = π y ↔ p x = p y) :
    ∃ e : PartialDiffeomorph B C Y Z n, e.source = π '' s ∧ e.target = p '' s ∧
      ∀ x ∈ s, e (π x) = p x :=
  exists_partialDiffeomorph_of_same_fibers_on (fun x _ ↦ hπ x) (fun x _ ↦ hp x) hs hs₀ he

end ComplexGeometry
